"""Optional domain & search plugins for G-ACG (kept strictly outside `core/`)."""

from .kronecker_replay import (
    generate_kronecker_valley_replay_module,
    kronecker_pack_poly,
    kronecker_unpack_poly,
)
from .polynomial import PolyMarginFunctions, PolyUtils, build_polynomial_primitives
from .program_evolver import ProgramEvolutionArchive, ast_structural_fingerprint

__all__ = [
    "PolyMarginFunctions",
    "PolyUtils",
    "ProgramEvolutionArchive",
    "ast_structural_fingerprint",
    "build_polynomial_primitives",
    "generate_kronecker_valley_replay_module",
    "kronecker_pack_poly",
    "kronecker_unpack_poly",
]
