REPORT:

Neither `answer_P` nor `answer_notP` was proved. The main exclusion from this line is: **a linear-syndrome seed passing the proposed OR-amplification test must have effective rank at least 9 and \(\mathbb F_2\)-degree at least 4.** These are independent necessary conditions. The exclusion combines exact computations with arguments below; it is not a Lean theorem about `Problem.P`.

Write \(u,v\) for the false- and true-side sensitivity caps, \(q\) for the fractional packing weight at zero, and \(M=\max(tu,v)\). The test is \(tq>M^2\). Effective rank means that we first restrict to the span of the columns, then quotient by all translation periods of \(g\). This preserves the concrete Boolean function. Constant functions have no sensitive blocks, so assume \(u,v\ge1\).

**Exact search through rank 5.** An inclusion-minimal sensitive block uses independent column types: deleting a nonempty zero-sum subset would give a smaller sensitive block. Thus a type set \(S\) is minimal precisely when it is independent and the only true syndrome on its span is \(\sum S\). Packing on these sets with capacities \(m_a\) is exact: distribute each set's weight uniformly over all choices of one concrete copy per type.

There were 46 normalized table orbits at rank 4 and 1,372 at rank 5. For rank 5, the enumeration first fixed a hyperplane, reduced its table modulo \(\mathrm{GL}(4,2)\), and reduced the complementary slice modulo translations and the stabilizer of the first slice. This gave 16,664 extensions before trying all 31 choices of hyperplane and identifying equivalent extensions.

For each table let \(D_{ya}=[g(y+a)\ne g(y)]\) and \(C_{yS}=\sum_{a\in S}D_{ya}\). A nonnegative row vector \(p\) with \(pC\ge\mathbf1\) gives
\[
q\le\sum_y p_y\bigl(u[ g(y)=0]+v[g(y)=1]\bigr).
\]
The solver supplied candidates; the inequalities were checked using integer numerators and a common denominator. With even the multiplicities relaxed to reals, the certified upper bounds on \(q/M\) for \(t=1,2,3\) were respectively \(7/4,5/4,1\). The last bound persists for \(t\ge3\): after normalizing \(M=1\), the false-row budget \(1/t\) only decreases.

The exact maxima with **integer** multiplicities and fractional block weights were:

| Caps \((u,v)\) | \((1,1)\) | \((1,2)\) | \((2,2)\) | \((2,3)\) | \((3,2)\) | \((3,3)\) | \((2,4)\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Maximum \(q\), rank \(\le5\) | 1 | 1 | 3 | 4 | 4 | 5 | 4 |

For the last four optimizations, branch-and-bound used rationally checked bounds and checked primal witnesses. For example, mask `0x1e01ffe` with types \(3,6,14,15,20,22,30\), one copy each, attains 5 at caps \((3,3)\) using \(\{3\},\{6\},\{14,15\},\{20,30\},\{22\}\).

**Why the search extends to rank 8 without enumerating its truth tables.** On the syndrome space put
\[
L=\sum_a m_a(1-T_a),\qquad
c(b)=\sum_{b\cdot a=1}m_a,
\]
where \(T_a\) is translation by \(a\). Walsh character \(b\) has eigenvalue \(2c(b)\). Regard \(g\) as a real \(0/1\) indicator. For any nonperiod \(z\), set \(h=g-T_zg\). Translation commutes with \(L\) and is a self-adjoint involution, so
\[
\langle h,Lh\rangle=2\langle h,Lg\rangle
                \le (u+v)\langle h,h\rangle .
\]
Indeed, each differing pair contributes the loads of one false and one true endpoint to \(\langle h,Lg\rangle\), and contributes 2 to \(\langle h,h\rangle\).

The Fourier support of \(h\) consists of the modes of \(g\) odd on \(z\). Consequently some such mode satisfies \(2c(b)\le u+v\). In the period-free quotient these cheap modes span the dual: otherwise a nonzero \(z\) annihilating them contradicts the preceding conclusion. There is also a stronger filter. Every mode of \(g\) with \(2c(b)>u+v\) belongs to the span of the *strictly* cheap characters \(2c(b)<u+v\). Otherwise choose \(z\) annihilating the strictly cheap characters but odd on that mode. The Rayleigh quotient would then strictly exceed \(u+v\).

Take a dual basis of cheap characters. In this basis every row of the column matrix has weighted row sum at most \(K=\lfloor(u+v)/2\rfloor\). Let \(W\) be the total active multiplicity, \(p\) the largest type multiplicity, and \(r\) the effective rank. Unit columns contribute at most \(rp\); every other column costs at least twice its multiplicity in row slots. Also, singleton packing weight is at most \(u\). Hence
\[
2W\le r(K+p),\qquad 2q\le W+u,\qquad p\le\min(u,v).
\]
In particular, at \(r\le8\), \(q\le 7u/2+v\). A hit would require
\[
M<t+7/2,
\]
by substituting \(u\le M/t,\ v\le M\) into \(M^2<tq\).

The case \(u=1\) cannot hit at any rank. Each true component is a subcube: along a true edge the set of free coordinate directions is unchanged, since a false corner cannot have two true neighbors. Distinct true components have distance at least three. Write \(P_i,N_i\) for the fixed ones and zeros of component \(i\). At the false origin its unique minimal block is \(P_i\ne\varnothing\), and \(|N_i|\le v-1\). If its packing weight is \(w_i\), then \(w_i\le1\). Coordinate capacities and component separation give
\[
(v-1)q\ \ge\ \sum_{i,j}w_iw_j |P_i\cap N_j|
\ \ge\ \tfrac32\Big(q^2-\sum_i w_i^2\Big)
\ \ge\ \tfrac32(q^2-q).
\]
Thus \(q\le v\) for \(q>0\), which suffices.

For \(u\ge2\), the inequality \(M<t+7/2\) leaves only \(t=1,\ M\le4\); \(t=2,\ M=4,5\); and \(t=3,\ M=6\). Two boxes disappear immediately. At caps \((4,4)\), a type of multiplicity 4 crossing anywhere exhausts both endpoint budgets. Translating that edge by any other column preserves both endpoint colors, so the crossing propagates and all other types are periods. Thus either the effective rank is one, or \(p\le3\), giving \(W\le28,\ q\le16\). At \((2,5)\) the row bound gives \(W\le20,\ q\le11<25/2\).

At \((2,2)\), the all-rank maximum is 3. Turn 8 checked this on ordinary input cubes: the numbers of essential-coordinate tables at arities \(0,\ldots,4\) were \(2,2,10,80,312\). In a least counterexample to relevance \(\le4\), the two slices on the last bit each have at most four relevant coordinates, whose union covers the others. Only arities 5 through 9 need testing. For each pair of support sizes, permute the two supports to an initial and a final segment. A join is legal exactly when the two slices differ and no disagreement hits an already degree-two vertex in either slice. There were zero essential joins at all five arities. Rational primal and dual packing checks on the smaller templates gave maxima \(0,1,2,2,3\).

This leaves three boxes. The profile counts below are counts **after** necessary screening, not truth-table orbit counts.

| Effective rank | Caps | Required \(q\) | Profiles tested | Surviving the Fourier influence bound |
|---:|---|---:|---:|---:|
| 7 | \((3,3)\) | \(>9\) | 75 | 0 |
| 7 | \((2,4)\) | \(>8\) | 4,303 | 0 |
| 8 | \((3,3)\) | \(>9\) | 15,126 | 0 |
| 8 | \((2,4)\) | \(>8\) | 110,093 | 39 |
| 8 | \((2,6)\) | \(>12\) | 943 | 0 |

Here is how the screens work:

- In these boxes \(p\le2\), using the saturated-edge argument for \((3,3)\). On the doubled types alone each slice, expressed in the type-coordinate cube, has caps at most \((1,\lfloor v/2\rfloor)\). Its true components are separated subcubes. For \(v\le4\) there is at most one, since codimension at most two precludes distance three. Each active doubled type is fixed in some such component, so no relation among doubled types can involve it: the relation would be a period of that slice. For \(v=6\) there are at most two components, since two codimension-three subcubes at distance three must fix the same three coordinates oppositely. With \(H\) doubled types, blocks using a light coordinate have weight at most \(W-2H\); all-heavy blocks have weight at most 2 per component by charging a required type. This gives the profile pruning thresholds used in turns 15–17.
- For each remaining profile form the allowed spectrum from the cheap modes and the span of the strictly cheap modes. For active type \(a\), let \(l_a\) count allowed modes odd on \(a\), and \(d_a\) be their maximum cut. Its influence is at least \(\max(1/l_a,2^{1-d_a})\). The first bound is Cauchy–Schwarz and Parseval applied to the nonzero derivative. For the second, a mode pulls back to parity on exactly \(c(b)\) concrete bits. The coordinate derivative therefore has real degree at most \(d_a-1\); a nonzero polynomial of degree \(k\) on the cube is nonzero on at least fraction \(2^{-k}\), by conditioning outside a maximum-degree monomial. Sum these influence bounds with multiplicity and compare to \(2uv/(u+v)\), the mean sensitivity upper bound obtained by counting the two colors' equal crossing incidences. Rank-8 rejections rounded the *lower* bound down to a \(10^{-6}\) grid.
- All 39 survivors had \(W=15,H=4\). Turn 18 found all 39 period-free completion problems UNSAT. This SAT result was not Lean-certified. There is also an independent reason to discard all 39: at caps \((2,4)\), **three distinct active doubled types are already impossible**, as explained below.

For the lower ranks not in the table: at \((3,3)\), \(r\le6\) gives \(W\le15,\ q\le9\). At \((2,6)\), \(r\le7\) gives \(W\le21,\ q<12\). At \((2,4)\), at most two doubled types imply unit-column mass at most \(r+2\), so \(2W\le r(K+1)+2\); for \(r\le6\) this gives \(q<8\). This completes the rank-\(\le8\) exclusion.

**The three-double obstruction.** Choose two copies of each of three active doubled types. For a fixed assignment to the remaining bits, the table is a mask on the three pair parities. For adjacent remaining assignments with masks \(f,h\), every sensitive parity direction costs two and a change to the adjacent slice costs one. The following is the local Lean certificate from turn 19; bit \(x\) of each mask is its output at parity assignment \(x\).

```lean
namespace DoubleSlice

def d₀ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x55) <<< 1) ||| ((f >>> 1) &&& 0x55))

def d₁ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x33) <<< 2) ||| ((f >>> 2) &&& 0x33))

def d₂ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x0f) <<< 4) ||| ((f >>> 4) &&& 0x0f))

def fits (f h : BitVec 8) : Prop :=
  let a := d₀ f
  let b := d₁ f
  let c := d₂ f
  let two := (a &&& b) ||| (a &&& c) ||| (b &&& c)
  let e := f ^^^ h
  ((~~~f) &&& (two ||| (e &&& (a ||| b ||| c)))) = 0 ∧
    (f &&& ((a &&& b &&& c) ||| (e &&& two))) = 0

def literal (f : BitVec 8) : Prop :=
  f = 0xaa ∨ f = 0x55 ∨ f = 0xcc ∨ f = 0x33 ∨ f = 0xf0 ∨ f = 0x0f

theorem frozen_or_empty_boundary (f h : BitVec 8)
    (hf : fits f h) (hh : fits h f) :
    f = h ∨ (f = 0 ∧ (h = 0xff ∨ literal h)) ∨
      (h = 0 ∧ (f = 0xff ∨ literal f)) := by
  unfold fits d₀ d₁ d₂ at hf hh
  unfold literal
  bv_decide

theorem fixed_slice_misses_direction (f : BitVec 8) (hf : fits f f) :
    d₀ f = 0 ∨ d₁ f = 0 ∨ d₂ f = 0 := by
  unfold fits d₀ d₁ d₂ at hf
  unfold d₀ d₁ d₂
  bv_decide

theorem three_regions_contra (a b c e A B C : ℝ)
    (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) (hc : 1/4 ≤ c)
    (he : 0 ≤ e) (hvol : a+b+c+e ≤ 1)
    (hA : 2*a*(1-a) ≤ A) (hB : 2*b*(1-b) ≤ B) (hC : 2*c*(1-c) ≤ C)
    (hbd : A+B+C ≤ 4*e) : False := by
  have lower (x : ℝ) (hl : 1/4 ≤ x) (hu : x ≤ 1/2) :
      3/8 ≤ 2*x*(1-x) := by
    have p := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3/4-x by linarith)
    nlinarith only [p]
  have la := lower a ha (by linarith)
  have lb := lower b hb (by linarith)
  have lc := lower c hc (by linarith)
  linarith only [ha,hb,hc,hvol,hA,hB,hC,hbd,la,lb,lc]

end DoubleSlice
```

The bridge from these lemmas to the obstruction is an argument on the ordinary cube of remaining bits. If the slice is fixed everywhere, it misses a heavy direction. Otherwise, by connectedness and `frozen_or_empty_boundary`, every slice is empty, full, or a literal. For all three heavy directions to be active there must be three nonempty regions, one for each literal direction. A literal region borders only empty slices and has exterior degree at most two: at a true parity assignment the heavy direction already spends two of the true cap four. Each region therefore has density at least \(1/4\), since a nonempty subset of a cube with internal minimum degree \(d\) has at least \(2^d\) vertices. The latter follows by induction, splitting on a varying coordinate and losing at most one internal neighbor.

A region of density \(a\) has outgoing edge count, normalized by cube size, at least \(2a(1-a)\): replace the bits of a uniform input successively by those of an independent uniform input. The expected number of membership changes equals that normalized edge count and is at least the probability of unequal endpoint memberships. At an empty slice, each edge to a literal changes the output on half the parity assignments, so the false cap two permits at most four such edges. These are precisely the inequalities in `three_regions_contra`. The local certificates and arithmetic compiled; this cube-to-certificate bridge was not formalized.

**Degree exclusion, independent of rank.** If the \(\mathbb F_2\)-degree is at most three, every active type derivative is a nonzero polynomial of degree at most two and hence has influence at least \(1/4\). Thus
\[
W\le\left\lfloor\frac{8uv}{u+v}\right\rfloor,\qquad q\le(W+u)/2.
\]
For \(u\ge2,v\ge3\), or \(u\ge4,v=2\), the latter bound divided by \(uv\) is at most \(4/(u+v)+1/(2v)\le1\). For \((3,2)\) the floor gives \(W\le9,\ q\le6\); for \((2,2)\) the exact maximum is 3. The \(u=1\) argument was given above. If \(v=1\), every minimal block is a singleton, since deleting each of its coordinates is sensitive at its true endpoint. Hence in every case \(q\le uv\), and \(tq\le tu\,v\le M^2\).

Turn 12 also compiled `SyndromeCut.cheap_hyperplane` without `sorry`, including its Walsh inversion, Parseval, and Laplacian helpers. Its conclusion is that some nonzero Fourier coefficient of the indicator has positive cut of cost at most \((u+v)/2\). The stronger spanning and strict-spectrum arguments above were not Lean-checked. No axiom audit was run.

The line is useful as a finite-rank screen, but the obstruction to settling \(P\) remains: the cheap-basis bound grows with rank, and the influence bound weakens as the allowed spectrum grows. The identity syndrome map represents every Boolean function, so excluding these ranks and degrees does not supply a uniform constant or a counterexample.
