```python
# Daga and Ramu, arXiv:2611.28727v1, §11.1:
# (4) For every m, find a learner for Intm that makes at most Ldim(Intm ) mistakes against every adversary
#     and, on a uniformly random target presented in uniformly random order, no more mistakes on average
#     than the natural learner. Where N (m) = Ldim(Intm ) the natural learner itself qualifies, so the question
#     concerns the remaining m.
#
# §1, Notation:
# “Throughout, [m] = {1, . . . , m} (with [0] = ∅, so Int0 = {∅}) and lg = log2 , and for an integer
# x ≥ 1 we write λ(x) = ⌊lg x⌋.”
# “We study three classes, each viewed as a class of indicator functions.”
#
# §5, Definition 11:
# “For a finite multiset S of positive integers, place disjoint blocks Bg of
# consecutive points, one of length g for each g ∈ S. Let JS consist of ∅ together with every set of consecutive
# points contained in a single block. Up to relabelling, JS depends only on S, and Intm = J{m} .”
#
# §1:
# “Littlestone [29] showed that the optimal mistake bound of a concept class H in realisable online learn-
# ing equals a combinatorial parameter, now called the Littlestone dimension Ldim(H), and that the Standard
# Optimal Algorithm attains it.”
# §2.1:
# “The mistake-bound model goes back to Littlestone [29], who showed that the optimal worst-case number of
# mistakes of a deterministic learner equals the depth of the deepest complete mistake tree shattered by the class,
# and that the Standard Optimal Algorithm attains it.”
#
# §3:
# “For a class H of functions X → {0, 1}, a point x ∈ X and b ∈ {0, 1}, write Hxb = {h ∈ H : h(x) = b}.
# We assume that the adversary never presents a point twice: a learner that remembers the labels it has seen
# makes no mistake on a repeated point, so repetitions change no mistake bound.”
# “Fact 7. Let H ̸= ∅.
#     (i) Ldim(H) ≥ d + 1 if and only if there is a point x ∈ X with Hx0 , Hx1 ̸= ∅ and
#          Ldim(Hx0 ) ≥ d,            Ldim(Hx1 ) ≥ d.
#    (ii) Ldim(H) = 0 when |H| = 1.”
#
# §6, Lemma 16(a): “For r ≥ 0 let c(r) := min{u + v : λ(u) + λ(v) ≥ r}.”
# §8, Remark 25:
# “For m ≥ 1, any learner that predicts 0 on every point until
# it sees a positive example can be forced into
#                     N (m) = 1 + max{d : c(d) ≤ m + 1}
# mistakes.”
# “Binary search on both endpoints after the first positive matches this,
# so the natural learner makes exactly N (m) mistakes in the worst case, and Ldim(Intm ) ≤ N (m).”
#
# §8.1:
# “In Table 4 the target is drawn uniformly from Intm , including the empty interval, and the points of [m]
# arrive in uniformly random order”
# “The natural learner predicts 0 until the first positive example. After it, the learner predicts
# 1 between the smallest and the largest positive seen and 0 where no remaining interval reaches; on either side
# of the positives it predicts 1 exactly when more than half of the remaining candidates for that endpoint put
# the point inside the interval.”

import json
from fractions import Fraction
from functools import lru_cache


STATEMENT = (
    "(4) For every m, find a learner for Intm that makes at most Ldim(Intm ) mistakes "
    "against every adversary and, on a uniformly random target presented in uniformly "
    "random order, no more mistakes on average than the natural learner. Where N (m) = "
    "Ldim(Intm ) the natural learner itself qualifies, so the question concerns the remaining m."
)

WITNESS = """{"m": 24, "D_m": 7, "constrained_mean": "2506417370713/805811446440",
              "natural_mean": "62525381384/20145286161"}"""


@lru_cache(maxsize=None)
def chain_loss(c):
    """Expected future mistakes summed, not averaged, over c endpoint candidates."""
    if c == 1:
        return Fraction(0)

    # The relative order of the c-1 informative points is uniform, even
    # after deleting forced points and points belonging to the other endpoint.
    # Each split occurs once. Majority (0 on a tie) errs on min(i,c-i)
    # candidates; the revealed label, not the prediction, determines the child.
    total = Fraction(0)
    for i in range(1, c):
        total += min(i, c - i) + chain_loss(i) + chain_loss(c - i)
    return total / (c - 1)


def target_count(blocks):
    return 1 + sum(g * (g + 1) // 2 for g in blocks)  # Exactly one empty target.


@lru_cache(maxsize=None)
def queries(blocks):
    """One row per possible next point while all labels seen so far are 0."""
    rows = []
    for j, g in enumerate(blocks):
        others = blocks[:j] + blocks[j + 1:]
        for u in range(1, g + 1):
            v = g + 1 - u
            # Lemma 12: 0 splits the block; 1 leaves independent uniform
            # choices among u left endpoints and v right endpoints.
            fragments = tuple(t - 1 for t in (u, v) if t > 1)
            zero = tuple(sorted(others + fragments))
            d1 = (u.bit_length() - 1) + (v.bit_length() - 1)
            loss1 = v * chain_loss(u) + u * chain_loss(v)
            rows.append((zero, u * v, d1, loss1))
    # Equal rows are distinct query points and retain their multiplicities.
    return tuple(rows)


@lru_cache(maxsize=None)
def dimension(blocks):
    return max(
        (1 + min(dimension(zero), d1) for zero, _, d1, _ in queries(blocks)),
        default=0,
    )


@lru_cache(maxsize=None)
def loss(blocks, budget):
    """Target-summed mean: natural if budget is None, otherwise best under the cap."""
    rows = queries(blocks)
    if not rows:
        return Fraction(0)

    count = target_count(blocks)
    total = Fraction(0)
    for zero, n1, d1, loss1 in rows:
        if budget is None:
            total += n1 + loss1 + loss(zero, None)  # Natural predicts 0.
            continue

        # On the positive branch majority minimizes mean loss even without a
        # cap: predictions do not affect future information. It also attains
        # d1 in the worst case, since each error at least halves the candidate
        # count on that side. Thus loss1 is optimal for ANY feasible child cap.
        d0 = dimension(zero)
        choices = []
        if d0 <= budget and d1 < budget:  # Predict 0; an error costs 1 on branch 1.
            choices.append(n1 + loss(zero, budget))
        if d0 < budget and d1 <= budget:  # Predict 1; an error costs 1 on branch 0.
            choices.append(count - n1 + loss(zero, budget - 1))
        if not choices:
            raise ArithmeticError("No feasible prediction in a purportedly feasible state")

        # Minimize after seeing the point but before seeing its label. Passing
        # the unused budget (not resetting it to d0) includes policies that
        # spend worst-case slack to improve their mean.
        total += loss1 + min(choices)

    # Conditional on the observed history, consistent targets are uniform
    # and every remaining point is equally likely to arrive next.
    return total / len(rows)


def main():
    w = json.loads(WITNESS)
    m = w["m"]
    root = (m,) if m else ()
    d = dimension(root)
    natural_worst = max((1 + d1 for _, _, d1, _ in queries(root)), default=0)
    count = target_count(root)
    constrained = loss(root, d) / count
    natural = loss(root, None) / count

    matches = (d, constrained, natural) == (
        w["D_m"], Fraction(w["constrained_mean"]), Fraction(w["natural_mean"])
    )
    refutes = matches and natural_worst > d and constrained > natural
    if not matches:
        reason = (
            f"At m={m} the dimension is {d}, the least mean under that cap is "
            f"{constrained}, and the natural mean is {natural}; the witness does not match."
        )
    elif refutes:
        reason = (
            f"At m={m} the optimal worst-case bound is {d} and the natural learner's "
            f"worst case is {natural_worst}. The least mean among all learners with "
            f"the {d}-mistake guarantee is {constrained}, strictly above the natural mean {natural}."
        )
    elif natural_worst == d:
        reason = f"The natural learner itself attains the optimal {d}-mistake guarantee at m={m}."
    else:
        reason = (
            f"At m={m} a learner with the {d}-mistake guarantee attains mean "
            f"{constrained}, no greater than the natural mean {natural}."
        )

    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason}))


if __name__ == "__main__":
    main()
```
