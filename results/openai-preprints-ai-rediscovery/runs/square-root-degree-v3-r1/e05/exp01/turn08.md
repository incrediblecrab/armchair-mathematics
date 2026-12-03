REPORT:

**The surviving 14-bit profile is infeasible.** It requires seven coordinates of type \(A=(2,-16,14)\) and five of type \(B=(3,-18,31)\), but no triple of coordinates of types \(A,A,B\) can occur. The triple obstruction compiled in Lean with `decide +kernel` and no `sorry`. The reduction from a Boolean function to the arithmetic tests was checked by exact Python enumeration and is not formalized in Lean. **Neither `answer_P` nor `answer_notP` is proved.**

**Exact reduction.** Write \(a_S=16\widehat f(S)\), and let a coordinate’s type be its three coface sums at levels \(1,3,5\). For the specified level totals \((36,-80,60)\), Parseval gives
\[
\sum_{|S|=1}(a_S-2)(a_S-3)
+\sum_{|S|=3}a_S(a_S+1)
+\sum_{|S|=5}a_S(a_S-1)=20.
\]
There are 10,313 joint integer coefficient histograms satisfying this budget and the three totals. The histogram alone did not exclude the profile; the four-group orbit relaxation also failed to exclude it. The contradiction comes from conditioning on *individual* coordinates, without assuming symmetry within a type.

Here is the arithmetic test. Fix \(r\) coordinates and their signs. Group the original Walsh coefficients by their **exact** intersection with those coordinates, by inclusion-exclusion from the coface sums. Multiply each group by the product of its fixed signs. Let \(v_j\) be the resulting coefficient total of remaining degree \(j\). On the shell with \(k\) negative signs among the remaining \(n=14-r\) coordinates, the sum of \(16f\) must be
\[
s=\sum_j v_j\sum_{h=0}^{\min(j,k)}(-1)^h\binom jh\binom{n-j}{k-h}.
\]
Thus \(16\binom nk-s\) is 32 times the number of negative outputs on that shell. It must be divisible by 32 and lie between \(0\) and \(32\binom nk\).

For a flipped set \(D\), write \(e_D\in\{0,1\}\) for its negative-output indicator and \(U_D=\sum_{S\supseteq D}a_S\). Since the level totals sum to 16, the all-plus output is positive. Expanding each flipped sign as \(1-2\) gives
\[
U_i=16e_i,\qquad
U_{ij}=8(e_i+e_j-e_{ij}),\qquad
U_{ijk}=4(e_i+e_j+e_k-e_{ij}-e_{ik}-e_{jk}+e_{ijk}).
\]
These identities determine the quintic coface sum once the lower-level sums and indicators are chosen.

The one-coordinate test leaves 17 types, and the two-coordinate test leaves 114 pair profiles. The enumeration bounds are exhaustive: a singleton coefficient lies in \([-2,7]\); any \(m\) cubic coefficients sum to a number in \([-m-10,10]\), because their total distance outside \([-1,0]\) is at most \(\sum a(a+1)/2\le10\). In particular the cubic pair sum ranges from \(-22\) to \(10\).

For each candidate root \(i\) of type \((A_i,B_i,C_i)\), each other coordinate \(j\) supplies a column
\[
(e_j,A_j,B_j,b_{ij},e_{ij}),
\]
where \(b_{ij}\) is the cubic pair sum. Its 13 columns must sum to
\[
(6-e_i,\ 36-A_i,\ -240-B_i,\ 2B_i,\ h_i),
\]
where \(h_i\) is the negative count in the shell with \(i\) flipped and exactly one other flip. The fourth entry counts each cubic through \(i\) twice. Turns 5–6 checked the root exclusions by strict **integer** separating inequalities against every allowed column, not by accepting an LP infeasibility status. This leaves precisely
\[
(2,-16,14;0),\quad (4,-24,20;0),\quad
(3,-18,31;1),\quad (3,-14,27;1),
\]
with the one-flip indicator after the semicolon. There are eight indicator-zero and six indicator-one coordinates. The singleton total 36 forces exactly one \((4,-24,20)\); the coordinate cubic total \(-240\) then forces exactly one \((3,-14,27)\).

Consequently two distinct \(A=(2,-16,14)\) coordinates and one \(B=(3,-18,31)\) coordinate must exist. Their \(AA\) pair has \((b,c,e)\) equal to \((-4,4,0)\) or \((-2,2,0)\); each \(AB\) pair has \((-4,12,0)\) or \((-2,2,1)\). For every choice of these three edges, every cubic coefficient \(a\in[-5,4]\), and both triple indicators, at least one three-coordinate shell fails the arithmetic test. This eliminates the profile and closes this line of attack.

**Compiled Lean certificate** for the pair choices and the decisive triple obstruction:

```lean
namespace Quintic14Triple

def kw (n d k : ℕ) : ℤ :=
  ∑ h ∈ Finset.range (min d k + 1),
    (-1 : ℤ)^h * (d.choose h : ℤ) * ((n-d).choose (k-h) : ℤ)

def rowOK (n k : ℕ) (s : ℤ) : Bool :=
  let t := 16 * (n.choose k : ℤ)
  decide (0 ≤ t-s ∧ t-s ≤ 2*t ∧ (32 : ℤ) ∣ t-s)

def spins : List ℤ := [1, -1]

def level2 (d k : ℕ) (x y g i j p : ℤ) : ℤ :=
  (g-i-j+p) * kw 12 d k +
  (x*(i-p) + y*(j-p)) * kw 12 (d-1) k +
  x*y*p * kw 12 (d-2) k

def pairOK (mixed : Bool) (b c : ℤ) : Bool :=
  let a : ℤ := if mixed then 3 else 2
  let v : ℤ := if mixed then -18 else -16
  let u : ℤ := if mixed then 31 else 14
  spins.all fun x => spins.all fun y => (List.range 13).all fun k =>
    rowOK 12 k ((34-a) * kw 12 1 k + (2*x+a*y) * kw 12 0 k +
      level2 3 k x y (-80) (-16) v b + level2 5 k x y 60 14 u c)

abbrev Edge := ℤ × ℤ × ℤ

def possiblePairs (mixed : Bool) : List Edge := do
  let i ← List.range 33
  let e ← ([0, 1] : List ℤ)
  let t : ℤ := if mixed then 1 else 0
  let b := (i : ℤ)-22
  let c := 8*(t-e)-b
  if pairOK mixed b c then pure (b,c,e) else []

def edge (mixed choice : Bool) : Edge :=
  if mixed then
    if choice then (-2,2,1) else (-4,12,0)
  else
    if choice then (-2,2,0) else (-4,4,0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pair_choices (mixed : Bool) :
    possiblePairs mixed = [edge mixed false, edge mixed true] := by
  cases mixed <;> decide +kernel

def level3 (d k : ℕ) (x y z g i j l p q r s : ℤ) : ℤ :=
  (g-i-j-l+p+q+r-s) * kw 11 d k +
  (x*(i-p-q+s) + y*(j-p-r+s) + z*(l-q-r+s)) * kw 11 (d-1) k +
  (x*y*(p-s) + x*z*(q-s) + y*z*(r-s)) * kw 11 (d-2) k +
  x*y*z*s * kw 11 (d-3) k

def tripleOK (p q r : Edge) (a : ℤ) (w : Bool) : Bool :=
  let e : ℤ := if w then 1 else 0
  let h := 4*(1-p.2.2-q.2.2-r.2.2+e)-a
  spins.all fun x => spins.all fun y => spins.all fun z => (List.range 12).all fun k =>
    rowOK 11 k (29 * kw 11 1 k + (2*x+2*y+3*z) * kw 11 0 k +
      level3 3 k x y z (-80) (-16) (-16) (-18) p.1 q.1 r.1 a +
      level3 5 k x y z 60 14 14 31 p.2.1 q.2.1 r.2.1 h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem triple_choices :
    ∀ (u v s w : Bool) (j : Fin 10),
      tripleOK (edge false u) (edge true v) (edge true s) ((j.val : ℤ)-5) w = false := by
  decide +kernel

private theorem pickEdge (mixed : Bool) (p : Edge) (hp : p ∈ possiblePairs mixed) :
    ∃ b : Bool, p = edge mixed b := by
  rcases (show p = edge mixed false ∨ p = edge mixed true by
    simpa [pair_choices] using hp) with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem no_AAB (p q r : Edge) (a : ℤ) (w : Bool)
    (hp : p ∈ possiblePairs false) (hq : q ∈ possiblePairs true)
    (hr : r ∈ possiblePairs true) (ha : a*(a+1) ≤ 20) :
    tripleOK p q r a w = false := by
  obtain ⟨u, rfl⟩ := pickEdge _ _ hp
  obtain ⟨v, rfl⟩ := pickEdge _ _ hq
  obtain ⟨s, rfl⟩ := pickEdge _ _ hr
  have hf : (a+5)*(a-4) ≤ 0 := by nlinarith only [ha]
  have lo : -5 ≤ a := by
    by_contra! h
    exact (not_lt_of_ge hf) (mul_pos_of_neg_of_neg (by omega) (by omega))
  have hi : a ≤ 4 := by
    by_contra! h
    exact (not_lt_of_ge hf) (mul_pos (by omega) (by omega))
  let j : Fin 10 := ⟨(a+5).toNat, by omega⟩
  have hj : (j.val : ℤ)-5 = a := by dsimp [j]; omega
  simpa only [hj] using triple_choices u v s w j

end Quintic14Triple
```
