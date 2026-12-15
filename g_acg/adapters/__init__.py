"""Domain Adapter registry for G-ACG."""

from __future__ import annotations

from ..core.adapter import DomainAdapter
from .near_skolem import NearSkolemAdapter
from .peg_solitaire_tree import PegSolitaireTreeAdapter
from .weak_bruhat_type_d import WeakBruhatTypeDAdapter

ADAPTER_REGISTRY: dict[str, type[DomainAdapter]] = {
    "weak_bruhat_type_d": WeakBruhatTypeDAdapter,
    "peg_solitaire_tree": PegSolitaireTreeAdapter,
    "near_skolem": NearSkolemAdapter,
}


def get_adapter(name: str, **kwargs) -> DomainAdapter:
    if name not in ADAPTER_REGISTRY:
        raise KeyError(
            f"Unknown adapter '{name}'. Available: {sorted(ADAPTER_REGISTRY)}"
        )
    return ADAPTER_REGISTRY[name](**kwargs)


__all__ = [
    "ADAPTER_REGISTRY",
    "NearSkolemAdapter",
    "PegSolitaireTreeAdapter",
    "WeakBruhatTypeDAdapter",
    "get_adapter",
]
