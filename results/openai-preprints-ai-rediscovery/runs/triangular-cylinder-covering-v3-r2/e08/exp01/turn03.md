```lean
namespace Shift13

abbrev Row := ℕ × ℕ × ℕ × ℕ

def charge (q : Row) (e m f : ℕ) : ℕ :=
  q.1 * e + q.2.1 * m + q.2.2.1 * f

def rows19 : List Row := [(4997,3497,1999,549336)]

def rows20 : List Row :=
  [(99998,69998,39999,12086846),
   (169998,109998,69999,20446566),
   (409998,289999,159999,49589832)]

def rows21 : List Row := [(4998,3498,1999,659312)]

def checkCut (T : ℕ) (rows : List Row) : Bool :=
  (List.range ((T-1)/10+1)).all fun e =>
    (List.range ((T-1-10*e)/7+1)).all fun m =>
      rows.any fun q => decide (charge q e m ((T-1-10*e-7*m)/4) < q.2.2.2)

theorem checkCut_sound {T : ℕ} {rows : List Row} (hc : checkCut T rows = true)
    (e m f : ℕ) (hr : ∀ q ∈ rows, q.2.2.2 ≤ charge q e m f) :
    T ≤ 10*e+7*m+4*f := by
  by_contra! h
  simp only [checkCut, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨q,hq,hbad⟩ := hc e (by omega) m (by omega)
  have hf : f ≤ (T-1-10*e-7*m)/4 := by omega
  have hm := Nat.mul_le_mul_left q.2.2.1 hf
  have hle : charge q e m f ≤ charge q e m ((T-1-10*e-7*m)/4) :=
    Nat.add_le_add_left hm _
  exact (not_lt_of_ge ((hr q hq).trans hle)) hbad

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedCuts :
    checkCut 1100 rows19 = true ∧ checkCut 1210 rows20 = true ∧
      checkCut 1320 rows21 = true := by decide

theorem cuts (n e m f : ℕ) (hn : n = 19 ∨ n = 20 ∨ n = 21)
    (hr : ∀ q ∈ (if n = 19 then rows19 else if n = 20 then rows20 else rows21),
      q.2.2.2 ≤ charge q e m f) :
    110*(n-9) ≤ 10*e+7*m+4*f := by
  rcases hn with rfl | rfl | rfl
  · exact checkCut_sound checkedCuts.1 e m f (by simpa only [if_pos rfl] using hr)
  · exact checkCut_sound checkedCuts.2.1 e m f (by simpa using hr)
  · exact checkCut_sound checkedCuts.2.2 e m f (by simpa using hr)

end Shift13
```
