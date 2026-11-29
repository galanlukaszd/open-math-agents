#!/usr/bin/env python3
"""Check the order-62 incidence inequalities using integer arithmetic."""

from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path

ORDER = 62
LOWER_CORE_ORDER = 21
UPPER_CORE_ORDER = 31
EQUALITIES = 10
RAMSEY_TRIANGLE = {2: 3, 3: 6, 4: 9, 5: 14, 6: 18, 7: 23, 8: 28, 9: 36}
WITNESS_CAP = {1: 2, 2: 8, 3: 17, 4: 31}


@dataclass(frozen=True)
class Case:
    core_order: int
    pure_full: int
    low: int
    star: bool
    degree_surplus: int
    ambient_deficit: int = 0

    def rhs(self):
        zero_budget = 0
        if self.low:
            target = 13 - self.pure_full + int(self.star)
            zero_budget = RAMSEY_TRIANGLE[target] - 1 - int(self.star)
        return (
            ORDER, self.core_order, self.low, self.pure_full, int(self.star),
            0, 0, 0, 0, self.low,
            4 * self.core_order + 5 * self.low, self.degree_surplus,
            -zero_budget, *(0 for _ in range(7)), self.ambient_deficit,
        )

    def label(self):
        return [self.core_order, self.pure_full, self.low, self.star,
                self.degree_surplus, self.ambient_deficit]


@dataclass(frozen=True)
class Vertex:
    kind: str
    degree: int
    core_degree: int
    triangle_degree: int
    occurrences: int
    pure_neighbors: int
    bare_core_neighbors: int
    bare_low_neighbors: int
    exchange_upper: int

    def path_row(self, case, mask):
        """One path inequality for a union of the three vertex classes."""
        core, pure, other = (bool(mask & bit) for bit in (1, 2, 4))
        target_size = (
            core * case.core_order + pure * case.pure_full
            + other * (ORDER - case.core_order - case.pure_full)
        )
        bare_degree = self.degree - self.triangle_degree
        a = self.pure_neighbors
        b = self.bare_core_neighbors
        # The starting vertex is pure and already a neighbor of the
        # intermediate vertex. It must be excluded from the target.
        extensions = core * b + pure * (a - 1) + other * (bare_degree - a - b)
        if self.kind in ("active", "low"):
            target_contains_vertex = core
        elif self.kind in ("pure", "center"):
            target_contains_vertex = pure
        else:
            target_contains_vertex = other
        source = self.kind in ("pure", "center")
        return (
            a * (extensions + (extensions > 0) + 2 * target_contains_vertex)
            - 2 * (target_size - pure) * source
        )

    def column(self, case):
        active = self.kind == "active"
        low = self.kind == "low"
        core = active or low
        full = self.kind in ("pure", "center")
        center = self.kind == "center"
        a = self.pure_neighbors
        b = self.bare_core_neighbors
        delta = (12 - self.degree) * active
        surplus = (self.core_degree - 8) * active
        adjusted_exchange = self.exchange_upper
        if case.low:
            adjusted_exchange -= 5 * delta + (17 if case.low == 1 else 16) * surplus
        else:
            adjusted_exchange -= 12 * delta + 18 * surplus
        zero_endpoint = case.low and not full and a == 0
        return (
            1, core, low, full, center,
            a - 12 * full,
            a * core - b * full,
            self.occurrences - (self.degree - self.core_degree) * active,
            b - (self.degree - self.triangle_degree) * core,
            self.bare_low_neighbors,
            adjusted_exchange,
            surplus,
            -int(zero_endpoint),
            *(self.path_row(case, mask) for mask in range(1, 8)),
            delta,
        )


def cases():
    """Cover all low-vertex cases and all remaining prohibited orders/surpluses."""
    for m in range(LOWER_CORE_ORDER, UPPER_CORE_ORDER + 1):
        for p in range(1, ORDER - m + 1):
            if 8 * p >= 6 * m - 88:
                # All degrees contribute an even total surplus of at least 2.
                yield Case(m, p, 0, False, 2 if m >= 25 else 4)
                if m <= 24:
                    yield Case(m, p, 0, False, 2, {21: 3, 22: 2, 23: 2, 24: 1}[m])
            if not 5 <= p <= 12:
                continue
            for low in range(1, m + 1):
                if 8 * p < 6 * m + 5 * low - 92:
                    continue
                if p <= 10:
                    yield Case(m, p, low, False, 2)
                if low == 1:
                    yield Case(m, p, low, True, 2)


def pure_vertices(case):
    p = case.pure_full
    for q in range(6):
        if case.low:
            # All pure full vertices are independent or form a star.
            yield Vertex("pure", 12, 0, 0, q, int(case.star), q, 0, 2 * q)
        else:
            for a in range(min(12 - q, p - 1) + 1):
                yield Vertex("pure", 12, 0, 0, q, a, q, 0, 2 * q)
    if case.star:
        for q in range(min(4, 12 - p) + 1):
            yield Vertex("center", 12, 0, 0, q, p - 1, q + 1, 1, 2 * q)
    if case.low:
        yield Vertex("low", 9, 8, 8, 0, int(case.star), 0, 0, 0)


def pure_outside_vertices(case):
    max_sees_low = int(case.low > 0 and not case.star)
    for d in range(12):
        delta = 12 - d
        core_bound = {9: 8, 10: 6, 11: 6}.get(d, d)
        for b in range(min(d, core_bound) + 1):
            for ell_edge in range(min(b, max_sees_low) + 1):
                q = b - ell_edge
                tight = d == 11 and b == 6
                if tight and ell_edge:
                    continue
                w_cap = 0 if tight else WITNESS_CAP.get(delta, ORDER)
                e = min(w_cap, (delta + 1) * q) - (2 * delta - 2) * q
                min_a = case.pure_full if ell_edge else (4 if tight else 0)
                for a in range(min_a, min(d - b, case.pure_full) + 1):
                    yield Vertex("other", d, 0, 0, q, a, b, ell_edge, e)


def nonpure_outside_vertices(case):
    max_sees_low = int(case.low > 0 and not case.star)
    for d in range(5, 13):
        delta = 12 - d
        for j in range(5, d + 1):
            for b in range(d - j + 1):
                for ell_edge in range(min(b, max_sees_low) + 1):
                    for q in range(b - ell_edge, b - ell_edge + j + 1):
                        e = -(j - 2) * q if delta == 0 else -(delta + j - 3) * q
                        min_a = case.pure_full if ell_edge else 0
                        for a in range(min_a, min(d - j - b, case.pure_full) + 1):
                            yield Vertex("other", d, 0, j, q, a, b, ell_edge, e)


def active_core_vertices(case):
    min_bare_degree = 2 if case.pure_full >= 13 else 1
    for d, c in product(range(10, 13), range(8, 11)):
        delta = 12 - d
        for j in range(c, d - min_bare_degree + 1):
            for b in range(d - j + 1):
                for a in range(min(d - j - b, case.pure_full) + 1):
                    for q in range(b, d - c - a + 1):
                        e = -(j - 2) * q if delta == 0 else -(delta + j - 3) * q
                        yield Vertex("active", d, c, j, q, a, b, 0, e)


def columns(case):
    for generator in (
        pure_vertices, pure_outside_vertices, nonpure_outside_vertices, active_core_vertices,
    ):
        for vertex in generator(case):
            yield vertex.column(case)


def dot(left, right):
    return sum(x * y for x, y in zip(left, right, strict=True))


def verify():
    cert_path = Path(__file__).with_name("certificate.json")
    entries = json.loads(cert_path.read_text())
    total = 0
    mixed = 0
    for case, entry in zip(cases(), entries, strict=True):
        label, weights = entry
        expected = case.label()
        if label != expected or len(weights) != len(case.rhs()):
            raise ValueError(f"wrong case or certificate length: {label}, expected {expected}")
        if not all(type(value) is int for value in weights):
            raise ValueError(f"noninteger weight: {label}")
        if any(weight < 0 for weight in weights[EQUALITIES:]):
            raise ValueError(f"negative inequality weight: {label}")
        if dot(weights, case.rhs()) <= 0:
            raise ValueError(f"nonpositive weighted right-hand side: {label}")
        for column in columns(case):
            if dot(weights, column) > 0:
                raise ValueError(f"vertex column violates certificate: {label}: {column}")
        total += 1
        mixed += case.low > 0
    print(f"Checked {total} cases with exact integers, including {mixed} with low core vertices.")
    print("The assumed incidence bounds force 21–24 core vertices, no low vertex, and degree surplus 2.")
    print("The ambient degree deficit is at most 2, 1, 1, or 0 at those four orders, respectively.")


if __name__ == "__main__":
    verify()
