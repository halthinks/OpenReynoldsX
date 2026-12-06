"""Embedded core-Lean-4 (`Init`-only) kernel prelude for OpenReynoldsX Finite-Volume & CHT certificates."""
from __future__ import annotations

import hashlib
from pathlib import Path

ORX_FV_KERNEL_PRELUDE_PATH: Path = Path(__file__).resolve().parent / "OpenReynoldsXFvKernel.lean"


def load_orx_fv_kernel_prelude() -> str:
    """Return the UTF-8 source text of `OpenReynoldsXFvKernel.lean`."""
    return ORX_FV_KERNEL_PRELUDE_PATH.read_text(encoding="utf-8")


def orx_fv_kernel_prelude_sha256() -> str:
    """Return the lowercase hex SHA-256 digest of `OpenReynoldsXFvKernel.lean`."""
    return hashlib.sha256(ORX_FV_KERNEL_PRELUDE_PATH.read_bytes()).hexdigest()


__all__ = [
    "ORX_FV_KERNEL_PRELUDE_PATH",
    "load_orx_fv_kernel_prelude",
    "orx_fv_kernel_prelude_sha256",
]
