"""Offline CHT compilation, STEP region splitting, and federated verification gates.

Provides zero-LLM, deterministic tooling connecting ``OpenReynoldsX`` (``LocalBackend``,
``DockerBackend``, and ``openreynolds.toolbox.verify``) to ``VibeMechanica``
(``TypedQuantity``, ``AcceptanceMeasure``) and ``DeslopX`` (``deslopx.evidence.receipt/v1``):

- ``openreynoldsx_federated_bridge``: Backend lifecycle wrapper, ``verify()`` / ``rungs()``
  gate, multi-region OpenFOAM ``postProcessing/`` CHT extractors, and zero-float
  content-addressed receipt emitter.
- ``openreynoldsx_cht_case_compiler``: Offline STEP + JSON component-power/airflow
  compiler emitting ``fine`` and ``coarse`` ``chtMultiRegionSimpleFoam`` case directories.
- ``openreynoldsx_step_region_splitter``: Offline ``gmsh==4.15.2`` / ``build123d==0.13.0``
  multi-solid STEP region splitter and pure-Python STL watertightness auditor.
"""

from __future__ import annotations

from .openreynoldsx_cht_case_compiler import (
    CHTCompilerError,
    CompiledCHTLadder,
    build_bridge_contract_kwargs,
    compile_cht_case_ladder,
)
from .openreynoldsx_federated_bridge import (
    AcceptanceMeasure,
    BridgeContractError,
    OpenReynoldsBridgeResult,
    CHTPressureDropSpec,
    CHTTemperatureSpec,
    CHTWallHeatFluxSpec,
    DeslopXScope,
    MeasureEvaluation,
    RequestedOutput,
    TypedQuantity,
    managed_backend,
    run_and_verify_cfd_contract,
)
from .openreynoldsx_step_region_splitter import (
    Build123d013Adapter,
    Gmsh415Adapter,
    RegionSelector,
    STEPSplitError,
    SplitRegionsResult,
    STLAuditReport,
    audit_stl_watertightness,
    detect_step_length_unit_scale_m,
    populate_cht_ladder_trisurfaces,
    split_step_into_region_stls,
)

__all__ = [
    "AcceptanceMeasure",
    "BridgeContractError",
    "OpenReynoldsBridgeResult",
    "Build123d013Adapter",
    "CHTCompilerError",
    "CHTPressureDropSpec",
    "CHTTemperatureSpec",
    "CHTWallHeatFluxSpec",
    "CompiledCHTLadder",
    "DeslopXScope",
    "Gmsh415Adapter",
    "MeasureEvaluation",
    "RegionSelector",
    "RequestedOutput",
    "STLAuditReport",
    "STEPSplitError",
    "SplitRegionsResult",
    "TypedQuantity",
    "audit_stl_watertightness",
    "build_bridge_contract_kwargs",
    "compile_cht_case_ladder",
    "detect_step_length_unit_scale_m",
    "managed_backend",
    "populate_cht_ladder_trisurfaces",
    "run_and_verify_cfd_contract",
    "split_step_into_region_stls",
]
