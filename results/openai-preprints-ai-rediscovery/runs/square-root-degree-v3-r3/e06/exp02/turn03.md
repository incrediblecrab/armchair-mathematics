```lean
section
set_option maxHeartbeats 0
set_option maxRecDepth 16384

-- Numerator of the Kushilevitz response at (a/s,...,f/s), scaled by s^3.
def tbK (s a b c d e f : ℤ) : ℤ :=
  let u := a+b
  let v := u+c
  let w := v+d
  s*s*v - s*(a*b+u*c) +
    d*(s*s-s*v+a*(b+c)) +
    e*(s*s-s*w+u*c+b*d) +
    f*(s*s-s*(w+e)+a*b+b*c+c*d+d*e+e*a)

-- These symmetries move a greatest color to position 5 and then,
-- while fixing position 5, a greatest remaining color to position 4.
theorem tbK_rotate (s a b c d e f : ℤ) :
    tbK s b c d e a f = tbK s a b c d e f := by unfold tbK; ring
theorem tbK_swap (s a b c d e f : ℤ) :
    tbK s f b d c e a = tbK s a b c d e f := by unfold tbK; ring

def tbVal (p q i : ℕ) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 16
  | 2 => p
  | 3 => 16-(p : ℤ)
  | 4 => q
  | _ => 16-(q : ℤ)

def tbAtom (i : ℕ) (g : ℤ) : ℕ × ℕ :=
  if i < 2 then (0,0) else if i < 4 then (g.natAbs,0) else (0,g.natAbs)

-- Multiaffinity makes each unit forward difference exactly 256 times
-- the corresponding probability derivative, even at complemented inputs.
def tbData (p q i j k l m n : ℕ) : ℤ × (ℕ × ℕ) :=
  let a := tbVal p q i
  let b := tbVal p q j
  let c := tbVal p q k
  let d := tbVal p q l
  let e := tbVal p q m
  let f := tbVal p q n
  let h := tbK 16 a b c d e f
  (h, tbAtom i (tbK 16 (a+1) b c d e f-h) +
      tbAtom j (tbK 16 a (b+1) c d e f-h) +
      tbAtom k (tbK 16 a b (c+1) d e f-h) +
      tbAtom l (tbK 16 a b c (d+1) e f-h) +
      tbAtom m (tbK 16 a b c d (e+1) f-h) +
      tbAtom n (tbK 16 a b c d e (f+1)-h))

def tbWeight : ℕ → ℕ → ℕ × ℕ
  | 1,4 | 1,6 | 2,4 | 2,6 | 2,7 => (1,2)
  | 1,8 => (1,4)
  | 3,8 => (3,5)
  | 4,6 | 4,7 | 4,8 => (3,4)
  | 5,7 | 5,8 => (6,7)
  | 6,8 => (12,13)
  | 7,8 => (32,33)
  | _,_ => (1,1)

def tbBound (p q : ℕ) (second : Bool) (a b : ℕ) : Bool :=
  if p = 2 ∧ q = 8 then
    if second then
      decide ((a ≤ 328 ∧ b ≤ 200) ∨ (a ≤ 128 ∧ b ≤ 328) ∨ (a = 0 ∧ b ≤ 384))
    else
      decide ((a ≤ 312 ∧ b = 0) ∨ (a ≤ 256 ∧ b ≤ 56) ∨ (a = 0 ∧ b ≤ 192))
  else
    let w := tbWeight p q
    decide (a*w.1+b*w.2 ≤ 386*(if second then w.2 else w.1))

def tbCheck (p q : ℕ) (data : ℤ × (ℕ × ℕ)) : Bool :=
  let good (t : ℕ) := data.1 == 256*(t : ℤ) || data.1 == 4096-256*(t : ℤ)
  (!good p || tbBound p q false data.2.1 data.2.2) &&
  (!good q || tbBound p q true data.2.1 data.2.2)

theorem tb_menu_certificate :
    ∀ (Q : Fin 8) (P : Fin Q.val) (n : Fin 6) (m : Fin (n.val+1))
      (i j k l : Fin (m.val+1)),
    tbCheck (P.val+1) (Q.val+1)
      (tbData (P.val+1) (Q.val+1) i j k l m n) = true := by
  decide

theorem tb_sharp_wirings :
    tbData 2 8 0 4 0 4 4 0 = (3584,(0,192)) ∧
    tbData 2 8 2 3 4 4 4 4 = (2048,(128,328)) := by
  decide

end
```
