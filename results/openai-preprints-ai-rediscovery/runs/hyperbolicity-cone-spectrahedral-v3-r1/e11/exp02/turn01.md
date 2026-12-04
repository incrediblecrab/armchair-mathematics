```lean
namespace QuarticNorm

def h (x y z w : ℝ) : ℝ :=
  x^2*y^2 + y^2*z^2 + z^2*x^2 + w^4 - 4*x*y*z*w

theorem sign_tangent (u v w s : ℝ) :
    h (1+s*u) (1+s*v) (1+s*w) 1 =
      s^2 * (2*(u^2+v^2+w^2) +
        s*(2*(u^2*v+u*v^2+v^2*w+v*w^2+w^2*u+w*u^2)-4*u*v*w) +
        s^2*(u^2*v^2+v^2*w^2+w^2*u^2)) := by
  unfold h
  ring

theorem axial_line (s : ℝ) :
    h s s s 1 = (s-1)^2 * (3*s^2+2*s+1) := by
  unfold h
  ring

theorem no_two_squares (a b c d e f : ℝ) :
    ¬ ∀ u v w : ℝ,
      (a*u+b*v+c*w)^2 + (d*u+e*v+f*w)^2 = 2*(u^2+v^2+w^2) := by
  intro H
  have ha : a^2+d^2=2 := by simpa using H 1 0 0
  have hb : b^2+e^2=2 := by simpa using H 0 1 0
  have hc : c^2+f^2=2 := by simpa using H 0 0 1
  have hab : a*b+d*e=0 := by nlinarith only [H 1 1 0, ha, hb]
  have hbc : b*c+e*f=0 := by nlinarith only [H 0 1 1, hb, hc]
  have hac : a*c+d*f=0 := by nlinarith only [H 1 0 1, ha, hc]
  have det :
      (a^2+d^2)*(b^2+e^2)*(c^2+f^2) +
        2*(a*b+d*e)*(b*c+e*f)*(a*c+d*f) -
        (a^2+d^2)*(b*c+e*f)^2 -
        (b^2+e^2)*(a*c+d*f)^2 -
        (c^2+f^2)*(a*b+d*e)^2 = 0 := by ring
  rw [ha, hb, hc, hab, hbc, hac] at det
  norm_num at det

theorem no_two_by_two_tangent (a b c d e f g j k : ℝ) :
    ¬ ∀ u v w z : ℝ,
      (z-(a*u+b*v+c*w))*(z-(g*u+j*v+k*w)) - (d*u+e*v+f*w)^2 =
        z^2-2*(u^2+v^2+w^2) := by
  intro H
  apply no_two_squares a b c d e f
  intro u v w
  have ht : g*u+j*v+k*w = -(a*u+b*v+c*w) := by
    nlinarith only [H u v w 1, H u v w 0]
  have hz := H u v w 0
  rw [ht] at hz
  nlinarith only [hz]

def quad (A B C D E F G H I J x y z w : ℝ) : ℝ :=
  A*x^2+B*y^2+C*z^2+D*w^2+E*x*y+F*x*z+G*x*w+H*y*z+I*y*w+J*z*w

theorem sign_average (A B C D E F G H I J : ℝ) :
    quad A B C D E F G H I J 1 1 1 1 +
    quad A B C D E F G H I J 1 (-1) (-1) 1 +
    quad A B C D E F G H I J (-1) 1 (-1) 1 +
    quad A B C D E F G H I J (-1) (-1) 1 1 = 4*(A+B+C+D) := by
  unfold quad
  ring

end QuarticNorm
```
