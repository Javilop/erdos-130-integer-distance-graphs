module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
Selected geometric and counting implications. Y is the scaled vertical coordinate.
-/
public section
namespace Audit

theorem zero_coeffs (a b c u v w : ℝ) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : a*u^2 + b*u + c = 0) (hv : a*v^2 + b*v + c = 0)
    (hw : a*w^2 + b*w + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : a*(u+v)+b = 0 := by
    exact (mul_eq_zero.mp (show (u-v)*(a*(u+v)+b) = 0 by linear_combination hu - hv)).resolve_left (sub_ne_zero.mpr uv)
  have h2 : a*(u+w)+b = 0 := by
    exact (mul_eq_zero.mp (show (u-w)*(a*(u+w)+b) = 0 by linear_combination hu - hw)).resolve_left (sub_ne_zero.mpr uw)
  have ha := (mul_eq_zero.mp (show (v-w)*a = 0 by linear_combination h1 - h2)).resolve_left (sub_ne_zero.mpr vw)
  subst a
  simp at h1
  exact ⟨rfl, h1, by simpa [h1] using hu⟩

theorem scale_foci {L x y m : ℝ} (h : x^2+y^2 = m^2)
    (j : (x-L)^2+y^2 = (m+1)^2) :
    2*L*x = L^2-1-2*m ∧ (2*L*y)^2 = 4*L^2*m^2 - (L^2-1-2*m)^2 := by
  have hx : 2*L*x = L^2-1-2*m := by linear_combination h - j
  refine ⟨hx, ?_⟩
  rw [← hx]
  linear_combination 4*L^2*h

theorem extra_distance {L x y c d k m : ℝ} (hx : 2*L*x = L^2-1-2*m)
    (h : x^2+y^2 = m^2) (t : (x-c)^2+(y-d)^2 = (m+k)^2) :
    d*(2*L*y) = ((c^2+d^2-k^2)*L-c*(L^2-1))+2*(c-k*L)*m := by
  linear_combination L*h - L*t - c*hx

theorem eliminate {L A B d m Y : ℝ}
    (hy : Y^2 = 4*L^2*m^2 - (L^2-1-2*m)^2) (hl : d*Y = A+B*m) :
    (B^2-4*d^2*(L^2-1))*m^2 + (2*A*B-4*d^2*(L^2-1))*m +
      (A^2 + (d*(L^2-1))^2) = 0 := by
  linear_combination d^2*hy - (d*Y + (A+B*m))*hl

theorem affine_hits {L A B d u v w U V W : ℝ} (hL : 1 < L)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : U^2 = 4*L^2*u^2 - (L^2-1-2*u)^2)
    (hv : V^2 = 4*L^2*v^2 - (L^2-1-2*v)^2)
    (hw : W^2 = 4*L^2*w^2 - (L^2-1-2*w)^2)
    (tu : d*U = A+B*u) (tv : d*V = A+B*v) (tw : d*W = A+B*w) :
    d = 0 ∧ A = 0 ∧ B = 0 := by
  obtain ⟨h, _, j⟩ := zero_coeffs _ _ _ _ _ _ uv uw vw
    (eliminate hu tu) (eliminate hv tv) (eliminate hw tw)
  have hd : d = 0 := by
    have hg : d*(L^2-1) = 0 := by nlinarith [sq_nonneg A, sq_nonneg (d*(L^2-1))]
    exact (mul_eq_zero.mp hg).resolve_right (by nlinarith)
  rw [hd] at h j
  exact ⟨hd, by nlinarith, by nlinarith⟩

theorem three_hits {L c d k u v w xu yu xv yv xw yw : ℝ} (hL : 1 < L)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : xu^2+yu^2 = u^2) (ju : (xu-L)^2+yu^2 = (u+1)^2)
    (tu : (xu-c)^2+(yu-d)^2 = (u+k)^2)
    (hv : xv^2+yv^2 = v^2) (jv : (xv-L)^2+yv^2 = (v+1)^2)
    (tv : (xv-c)^2+(yv-d)^2 = (v+k)^2)
    (hw : xw^2+yw^2 = w^2) (jw : (xw-L)^2+yw^2 = (w+1)^2)
    (tw : (xw-c)^2+(yw-d)^2 = (w+k)^2) :
    d = 0 ∧ ((c = 0 ∧ k = 0) ∨ (c = L ∧ k = 1)) := by
  obtain ⟨px, py⟩ := scale_foci hu ju
  obtain ⟨qx, qy⟩ := scale_foci hv jv
  obtain ⟨sx, sy⟩ := scale_foci hw jw
  obtain ⟨hd, ha, hb⟩ := affine_hits hL uv uw vw py qy sy
    (extra_distance px hu tu) (extra_distance qx hv tv) (extra_distance sx hw tw)
  have hc : c = k*L := by linarith
  rw [hc, hd] at ha
  have he : k*(k-1)*(L*(L^2-1)) = 0 := by linear_combination ha
  have nz : 0 < L*(L^2-1) := mul_pos (by linarith) (by nlinarith)
  have hk := (mul_eq_zero.mp he).resolve_right (ne_of_gt nz)
  rcases mul_eq_zero.mp hk with h | h
  · exact ⟨hd, Or.inl ⟨by simp [hc,h], h⟩⟩
  · have h1 : k = 1 := by linarith
    exact ⟨hd, Or.inr ⟨by simp [hc,h1], h1⟩⟩

theorem profile_size {q m d : ℝ} (hq : 2 ≤ q) (hm : 0 < m) (hd : d = q*m) :
    d^2 ≤ 2*(d*(q-1))*(m+1) := by
  subst d
  have hp : 0 < q := by linarith
  have hn : 0 ≤ 2*q*m*(q-1) := by
    have hg : 0 ≤ q-1 := by linarith
    positivity
  linear_combination (q*m^2)*hq + hn

theorem incidence {N q m d u e D : ℝ} (hN : 0 < N) (hq : 2 ≤ q) (hm : 0 < m)
    (hd : d = q*m) (hu : 0 < u) (ht : 2*N ≤ (m+1)*u)
    (hi : d*(q-1)*(m+1)*u^2 ≤ N*(4*e + d*(q-1)*u))
    (hmax : 2*e ≤ u*D) :
    d^2*u ≤ 8*N*D := by
  apply le_of_mul_le_mul_left _ hu
  have hp : 0 < q := by linarith
  have hf : 0 < d := by rw [hd]; positivity
  have hn : 0 ≤ q-1 := by linarith
  have h := profile_size hq hm hd
  linear_combination 4*hi + (2*d*(q-1)*u)*ht + (u^2)*h + (8*N)*hmax

end Audit
