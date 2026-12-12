"""Abstract domains: Interval (non-relational), Zone (DBM), and Octagon (Miné 2006)."""

from .base import AbstractDomain, Interval, LinearExpr, INF, NEG_INF
from .interval import IntervalDomain
from .zone import ZoneDomain
from .octagon import OctagonDomain


def make_domain(name: str, var_names):
    key = name.lower()
    if key == "interval":
        return IntervalDomain.top(var_names)
    if key == "zone":
        return ZoneDomain.top(var_names)
    if key == "octagon":
        return OctagonDomain.top(var_names)
    raise ValueError(f"Unknown abstract domain: {name!r}. Choose from interval, zone, octagon.")


__all__ = [
    "AbstractDomain",
    "Interval",
    "LinearExpr",
    "INF",
    "NEG_INF",
    "IntervalDomain",
    "ZoneDomain",
    "OctagonDomain",
    "make_domain",
]
