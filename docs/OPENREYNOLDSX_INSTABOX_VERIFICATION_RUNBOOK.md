# OpenReynoldsX — Linux InstaBox Two-Mesh CHT Verification Runbook

Verification target: deterministic offline compilation, STEP solid-region splitting, and two-mesh (`fine`, `coarse`) OpenFOAM conjugate heat transfer (CHT) and pressure-drop verification through `openreynolds.federated`, emitting `VibeMechanica` `TypedQuantity` / `AcceptanceMeasure` records and a zero-float `deslopx.evidence.receipt/v1` receipt.

## 1. Scope & Qualification Boundary

- **Software gate only**: Verifies multi-solid STEP length-unit scaling and per-region STL watertightness (`open_edges == 0`, `non_manifold_edges == 0`, `inconsistent_winding_edges == 0`, `non_manifold_vertices == 0`, `outward_normals == True`), deterministic `chtMultiRegionSimpleFoam` case compilation, mesh integrity (`checkMesh`), wall $y^+$, global continuity (`<= 1e-3`), settled history (`<= 1.0%` over the final tenth), two-mesh GCI/discretisation spread (`<= 5.0%`), exact-`Decimal` CHT patch/volume temperatures and pressure drop, and content-addressed SHA-256 receipts.
- **Offline & telemetry-clean**: Runs locally on an isolated task-owned Linux InstaBox with `openreynolds sharing off`, zero external network calls during CAD splitting, case compilation, solver runs, or receipt generation, and zero symlink traversal.
- **Physical claim ceiling**: `openfoam_case_code_verified_not_hardware_qualified`. Thermocouple calibration, TIM contact resistance, PCB copper anisotropy, fan curve impedance, and physical hardware qualification remain `NOT_DEMONSTRATED`.

## 2. Provision Fresh Task-Owned Linux InstaBox

Provision a dedicated Debian 13 (`x86_64`, 4 vCPU, 8192 MiB RAM, 20 GiB `/data`, Python 3.11+) universal Linux InstaBox (for example `draft-openreynoldsx-cht-gate-YYYYMMDD`) with an explicit `delete-after` TTL so no personal machine or shared CI runner is touched.

Check out the branch cleanly at `/data/src/OpenReynoldsX` and record exact Git blob SHA-1 and SHA-256 identities of the additive files before execution:

```bash
cd /data/src/OpenReynoldsX
git hash-object \
  openreynolds/federated/__init__.py \
  openreynolds/federated/openreynoldsx_federated_bridge.py \
  openreynolds/federated/openreynoldsx_cht_case_compiler.py \
  openreynolds/federated/openreynoldsx_step_region_splitter.py \
  tests/test_openreynoldsx_federated_bridge.py \
  tests/test_openreynoldsx_cht_case_compiler.py \
  tests/test_openreynoldsx_step_region_splitter.py \
  docs/OPENREYNOLDSX_INSTABOX_VERIFICATION_RUNBOOK.md
```

## 3. Install Local Toolchain & Disable Telemetry

Install `OpenReynoldsX` (with optional `[cad]` extras when running live `gmsh==4.15.2` / `build123d==0.13.0` STEP tessellation) from your local wheelhouse, disable trace sharing immediately, and verify local OpenFOAM (`v2512`) or sandboxed Docker readiness:

```bash
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install --no-index --find-links /data/wheels -e "/data/src/OpenReynoldsX[cad]"
openreynolds sharing off
openreynolds doctor --local --json
```

Confirm `"sharing"` reports disabled and `"workspace"` passes `blockMesh` preflight.

## 4. Static Compilation & 25-Test Regression Suite Gate

Run syntax compilation and all three offline regression suites before touching any solver case (optionally pointing `VIBEMECHANICA_WHL` and `DESLOPX_WHL` at staged wheel files to cross-check live package parsers and `mech_oracles` watertightness parity):

```bash
python3 -m py_compile \
  openreynolds/federated/__init__.py \
  openreynolds/federated/openreynoldsx_federated_bridge.py \
  openreynolds/federated/openreynoldsx_cht_case_compiler.py \
  openreynolds/federated/openreynoldsx_step_region_splitter.py \
  tests/test_openreynoldsx_federated_bridge.py \
  tests/test_openreynoldsx_cht_case_compiler.py \
  tests/test_openreynoldsx_step_region_splitter.py

python3 -m unittest discover -s tests -p 'test_openreynoldsx_*.py' -v
```

Expected result: `Ran 25 tests ... OK` (`exit 0`).

## 5. Compile STEP + Power Spec, Split Per-Region STLs, & Solve Two-Mesh Ladder

### Step 5.1 — Compile `fine` and `coarse` `chtMultiRegionSimpleFoam` Cases & Split Per-Region STLs

```bash
python3 -m openreynolds.federated.openreynoldsx_cht_case_compiler \
  --step /data/inputs/enclosure_assembly.step \
  --spec /data/inputs/enclosure_cht_spec.json \
  --out-dir /data/work/openreynoldsx-gate/ladder \
  --refinement-ratio 1.35

python3 -m openreynolds.federated.openreynoldsx_step_region_splitter \
  --step /data/inputs/enclosure_assembly.step \
  --spec /data/inputs/enclosure_cht_spec.json \
  --case-ladder-dir /data/work/openreynoldsx-gate/ladder \
  --backend gmsh
```

Verify both `/data/work/openreynoldsx-gate/ladder/fine/constant/triSurface/regions_manifest.json` and `/data/work/openreynoldsx-gate/ladder/coarse/constant/triSurface/regions_manifest.json` report `"watertight": true` across all solid component regions.

### Step 5.2 — Option A: Sandboxed No-Network Container (`--backend docker`)

```bash
python3 -m openreynolds.federated.openreynoldsx_federated_bridge \
  /data/work/openreynoldsx-gate/ladder/fine \
  /data/work/openreynoldsx-gate/ladder/coarse \
  --backend docker \
  --staging-dir /data/work/openreynoldsx-gate/pulled_cases \
  --solve-cmd "./Allrun" \
  --project-id textpcb \
  --revision-id "$(git -C /data/src/OpenReynoldsX rev-parse HEAD)" \
  --quantity "temp_mosfet_q1/volFieldValue.dat:max_T" \
  --cht-temp "t_mosfet_q1=temp_mosfet_q1/volFieldValue.dat:max_T@K->degC<=105" \
  --cht-temp "t_mlcc_bank=temp_mlcc_bank/volFieldValue.dat:max_T@K->degC<=85" \
  --pressure-drop "dp_enclosure=inlet_pressure/surfaceFieldValue.dat:areaAverage_p-outlet_pressure/surfaceFieldValue.dat:areaAverage_p<=35" \
  --out-receipt /data/work/openreynoldsx-gate/cht_receipt.json \
  --out-witness /data/work/openreynoldsx-gate/cht_witness.json
```

### Step 5.3 — Option B: Retained Pre-Solved Case Ladder (`--backend retained`)

When `./Allrun` (`blockMesh`, `snappyHexMesh -overwrite`, `splitMeshRegions -cellZonesOnly -overwrite`, `chtMultiRegionSimpleFoam`, and `checkMesh -allRegions`) has already run natively on the InstaBox, invoke the generated bridge contract manifest directly:

```bash
python3 - << 'PY'
import json, subprocess, sys
manifest = json.loads(open("/data/work/openreynoldsx-gate/ladder/bridge_invocation.json").read())
sys.exit(subprocess.call([sys.executable, "-m", "openreynolds.federated.openreynoldsx_federated_bridge", *manifest["bridge_cli_args"]]))
PY
```

## 6. Exit-Code & Receipt Verification Table

| Exit Code | Receipt `verdict` | Receipt `execution_class` | Gate Interpretation |
| --- | --- | --- | --- |
| `0` | `passed` | `native` or `retained` | All 6 `verify()` checks passed and all CHT `AcceptanceMeasure` margins are nonnegative |
| `1` | `failed` | `native` or `retained` | Required `verify()` check returned `FAIL`, solver exited non-zero, or CHT threshold exceeded |
| `1` | `inconclusive` | `native` or `retained` | Single mesh supplied (`grid` = `NOT DONE`) or a requested `postProcessing` series is missing |
| `2` | `unavailable` | `not-executed` or `native` | Missing/symlinked case path, solver job timed out, unknown `--require` check, or output file collision |

Verify zero-float canonical compliance and exact SHA-256 binding on the emitted receipt:

```bash
python3 - << 'PY'
import hashlib, json, pathlib

raw = pathlib.Path("/data/work/openreynoldsx-gate/cht_receipt.json").read_bytes()
witness_raw = pathlib.Path("/data/work/openreynoldsx-gate/cht_witness.json").read_bytes()

def reject_float(v):
    raise ValueError(f"Forbidden float in receipt: {v}")

receipt = json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
json.loads(witness_raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)

expected_witness_sha = hashlib.sha256(witness_raw.rstrip(b"\n")).hexdigest()
assert receipt["schema"] == "deslopx.evidence.receipt/v1"
assert receipt["receipt_sha256"] == expected_witness_sha
assert receipt["verdict"] == "passed"
print("PASS receipt_record_sha256 =", hashlib.sha256(raw.rstrip(b"\n")).hexdigest())
PY
```

## 7. Evidence Capture & Ephemeral InstaBox Teardown

1. Record the `git hash-object` SHA-1s, `cht_receipt.json` `receipt_sha256`, `input_manifest_sha256`, and `receipt_record_sha256` in your verification log.
2. Delete only the task-owned Linux InstaBox (`draft-openreynoldsx-cht-gate-YYYYMMDD`) and verify via machine list readback that the temporary instance and disk are absent.
