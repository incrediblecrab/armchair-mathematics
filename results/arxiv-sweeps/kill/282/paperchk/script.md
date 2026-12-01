```python
# Liao and Zhu, end of §6 (displayed mathematics transcribed in TeX):
#
# A natural candidate is the Leray model of the Boolean matroid mentioned in the introduction
# whose graded Frobenius series is
#   Q^{lab}_n(x;t,y) = \sum_{k,r} \Phi_{n,k,r}(x;q)|_{q=1} t^r y^k.
# One needs to find a further q-grading so that the triply graded Hilbert series of the refined Leray
# model of the Boolean matroid is given by
#   \sum_{\pi\in B_n} y^{\operatorname{neg}(\pi)} t^{\operatorname{exc}(\pi)} q^{\operatorname{al}^{\mathrm{col}}(\pi)}.
#
# §1.1:
# Let [n] := {1, 2, . . . , n} and let S_n denote the symmetric group, which we identify with the set
# of permutations of [n].
# Recently, Backman, Danner, Liao, and Stepheson [Bac+26; Bac+] studied a bigraded algebra
# called the Leray model of a Boolean matroid, which extends the corresponding Chow ring.
#
# §2.1:
# Denote [\bar n] := {\bar i : i ∈ [n]}. A bicolored permutation π on [n] is
# a bijection on [n] ∪ [\bar n] satisfying π(\bar i) = \overline{π(i)} for any i ∈ [n] ∪ [\bar n].
# For simplicity, we write π_i as the image π(i) and adopt the convention that \bar{\bar i} = i.
# Since a bicolored permutation π is solely determined by its image on [n], we may write
# π = π_1 π_2 ··· π_n, which is called the window notation of π.
# We say that a bicolored permutation π has k bars, denoted by neg(π) = k, if there are k barred
# entries in its window notation. For i ∈ [n], we write |\bar i| := i and |π| to be the permutation
# obtained from π by removing all the bars. Let B_n be the set of bicolored permutations on [n]
# and B_{n,k} be the subset of those permutations with k bars. Most of the time throughout this
# paper, we adopt the following total order on the bicolored integers from 1 to n:
#   (2.1)  \bar 1 < \bar 2 < ··· < \bar n < 1 < 2 < ··· < n
# Under this order, we define the excedance set EXC(π) and the excedance number exc(π) of a
# bicolored permutation π by
#   EXC(π) := {i ∈ [n] : π_i > i},     exc(π) := |EXC(π)|,
#
# §2.2:
# Fix n ≥ 1. An affine permutation of period n is a bijection f : Z → Z satisfying
#   f(i + n) = f(i) + n     (i ∈ Z).
# For n = 1 all elements are global shifts; define their length to be zero. Equivalently, ℓ(f) is
# the number of equivalence classes of pairs (i, j) satisfying i < j and f(i) > f(j), under
# simultaneous translation of both indices by n. Each class has a unique representative whose
# first index is in [n], so
#   (2.4)  ℓ(f) = #{(i, j) ∈ [n] × Z : i < j, f(i) > f(j)}.
#
# §3:
# For each π ∈ B_n, we define the corresponding affine permutation f_π by setting its window
# notation [f_π(1), f_π(2), . . . , f_π(n)] to be
#   f_π(i) := \begin{cases}
#       π_i − 2n & \text{if } π_i > i \\
#       |π_i| − n & \text{if } π_i \text{ is barred} \\
#       π_i & \text{otherwise}
#   \end{cases}.
#   (ii) DEX(π) = DES(f_π|_[n]) := {i ∈ [n − 1] : f_π(i) > f_π(i + 1)}.
#
# Definition 1.1. Let π ∈ B_{n,k} with exc(π) = r. The alignment number of π, denoted by
# al^{col}(π), is defined by normalizing the affine length of f_π as follows:
#   (1.2)  al^{col}(π) := ℓ(f_π) − r(n − k − r).
# Definition 1.2. For n ≥ 1, 0 ≤ k ≤ n, and 0 ≤ r ≤ n − k, define the q-analogue of the bicolored
# Eulerian quasisymmetric function by
#   (1.3)  Φ_{n,k,r}(x;q) := \sum_{\pi\in B_{n,k},\,exc(π)=r} q^{al^{col}(π)} F_{DEX(π),n}(x).
#
# §2.4:
# Let x = (x_1, x_2, . . .) be commuting indeterminates.
# For n ≥ 1 and S ⊆ [n − 1], the fundamental quasisymmetric function, in the convention of this
# paper, is
#   (2.7)  F_{S,n}(x) := \sum_{1≤i_1≤···≤i_n,\,a∈S⇒i_a<i_{a+1}} x_{i_1}···x_{i_n}.

import json
from collections import Counter
from itertools import combinations, permutations, product


PAPER_STATEMENT = (
    "One needs to find a further q-grading so that the triply graded Hilbert "
    "series of the refined Leray model of the Boolean matroid is given by "
    r"\sum_{\pi\in B_n} y^{\operatorname{neg}(\pi)} "
    r"t^{\operatorname{exc}(\pi)} q^{\operatorname{al}^{\mathrm{col}}(\pi)}."
)

WITNESS = r"""
{"n": 2, "t_degree": 0, "target_y1_counts_by_q": {"0": 1, "1": 2},
 "target_y2_counts_by_q": {"1": 1, "0": 1}, "required_y2_q0_dimension": 1,
 "maximum_y2_q0_dimension_from_products": 0}
"""


def affine_length(window):
    n = len(window)

    def f(j):
        shift, pos = divmod(j - 1, n)
        return window[pos] + shift * n

    # j - 2n < f(j) <= j, so j >= i + 2n cannot contribute to (2.4).
    return sum(
        fi > f(j)
        for i, fi in enumerate(window, 1)
        for j in range(i + 1, i + 2 * n)
    )


def target_series(n):
    h = Counter()
    for sigma in permutations(range(1, n + 1)):
        for bars in product((False, True), repeat=n):
            exc = tuple(
                not barred and value > i
                for i, (value, barred) in enumerate(zip(sigma, bars), 1)
            )
            k, r = sum(bars), sum(exc)
            window = tuple(
                value - n * (barred + 2 * exceeded)
                for value, barred, exceeded in zip(sigma, bars, exc)
            )
            q = affine_length(window) - r * (n - k - r)
            h[r, k, q] += 1
    return h


def comparison_algebra():
    # A test of the numerical inference, NOT a presentation of the Leray model.
    # Take x,z even and a,b,c odd over C. Kill all monomials not dividing
    # xa, ab, c, or z. The surviving divisors are a basis of this quotient;
    # those of length >= 2 are a basis of the square of its augmentation ideal.
    degrees = {
        "x": (1, 0, 0), "a": (0, 1, 0), "b": (0, 1, 1),
        "c": (0, 1, 1), "z": (0, 2, 0),
    }
    basis = {
        divisor
        for word in ("xa", "ab", "c", "z")
        for size in range(len(word) + 1)
        for divisor in combinations(word, size)
    }
    h, products = Counter(), Counter()
    for monomial in basis:
        degree = tuple(sum(degrees[g][i] for g in monomial) for i in range(3))
        h[degree] += 1
        if len(monomial) >= 2:
            products[degree] += 1
    return h, products


def decide(w):
    n, t = w["n"], w["t_degree"]
    if (n, t) != (2, 0):
        raise ValueError("The supplied product certificate concerns n=2, t=0.")

    h = target_series(n)
    for k in (1, 2):
        actual = {str(q): d for (r, y, q), d in h.items() if (r, y) == (t, k)}
        if actual != w[f"target_y{k}_counts_by_q"]:
            return False, f"The claimed y^{k} counts disagree with the defining sum."

    needed = h[t, 2, 0]
    d = h[t, 1, 0]
    # All target q-degrees are nonnegative. Even granting alternation, the
    # resulting exterior-square bound is on a product image, not its codomain.
    product_bound = d * (d - 1) // 2
    if needed != w["required_y2_q0_dimension"]:
        return False, "The claimed required dimension disagrees with the target."
    if product_bound != w["maximum_y2_q0_dimension_from_products"]:
        return False, "The claimed product bound disagrees with the exterior-square calculation."
    if needed <= product_bound:
        return False, "The proposed dimension inequality gives no obstruction."

    other_h, products = comparison_algebra()
    if other_h != h or products[t, 2, 0] != product_bound:
        raise ArithmeticError("The comparison algebra did not certify the numerical distinction.")

    return False, (
        f"The counts agree, but {product_bound} bounds alternating products, "
        f"not the whole (t,y,q)=(0,2,0) component of dimension {needed}. "
        "The supplied paper gives no multiplication rule or generation result "
        "showing that these products span that component of the Leray model."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
