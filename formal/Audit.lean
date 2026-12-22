module
public import Transfer
public section
namespace Interface

theorem zero_coeffs (a b c u v w : ℝ) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : a*u^2 + b*u + c = 0) (hv : a*v^2 + b*v + c = 0)
    (hw : a*w^2 + b*w + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := Audit.zero_coeffs a b c u v w uv uw vw hu hv hw

theorem scale_foci {L x y m : ℝ} (h : x^2+y^2 = m^2)
    (j : (x-L)^2+y^2 = (m+1)^2) :
    2*L*x = L^2-1-2*m ∧ (2*L*y)^2 = 4*L^2*m^2 - (L^2-1-2*m)^2 := Audit.scale_foci h j

theorem extra_distance {L x y c d k m : ℝ} (hx : 2*L*x = L^2-1-2*m)
    (h : x^2+y^2 = m^2) (t : (x-c)^2+(y-d)^2 = (m+k)^2) :
    d*(2*L*y) = ((c^2+d^2-k^2)*L-c*(L^2-1))+2*(c-k*L)*m := Audit.extra_distance hx h t

theorem eliminate {L A B d m Y : ℝ}
    (hy : Y^2 = 4*L^2*m^2 - (L^2-1-2*m)^2) (hl : d*Y = A+B*m) :
    (B^2-4*d^2*(L^2-1))*m^2 + (2*A*B-4*d^2*(L^2-1))*m +
      (A^2 + (d*(L^2-1))^2) = 0 := Audit.eliminate hy hl

theorem affine_hits {L A B d u v w U V W : ℝ} (hL : 1 < L)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : U^2 = 4*L^2*u^2 - (L^2-1-2*u)^2)
    (hv : V^2 = 4*L^2*v^2 - (L^2-1-2*v)^2)
    (hw : W^2 = 4*L^2*w^2 - (L^2-1-2*w)^2)
    (tu : d*U = A+B*u) (tv : d*V = A+B*v) (tw : d*W = A+B*w) :
    d = 0 ∧ A = 0 ∧ B = 0 := Audit.affine_hits hL uv uw vw hu hv hw tu tv tw

theorem three_hits {L c d k u v w xu yu xv yv xw yw : ℝ} (hL : 1 < L)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hu : xu^2+yu^2 = u^2) (ju : (xu-L)^2+yu^2 = (u+1)^2)
    (tu : (xu-c)^2+(yu-d)^2 = (u+k)^2)
    (hv : xv^2+yv^2 = v^2) (jv : (xv-L)^2+yv^2 = (v+1)^2)
    (tv : (xv-c)^2+(yv-d)^2 = (v+k)^2)
    (hw : xw^2+yw^2 = w^2) (jw : (xw-L)^2+yw^2 = (w+1)^2)
    (tw : (xw-c)^2+(yw-d)^2 = (w+k)^2) :
    d = 0 ∧ ((c = 0 ∧ k = 0) ∨ (c = L ∧ k = 1)) := Audit.three_hits hL uv uw vw hu ju tu hv jv tv hw jw tw

theorem profile_size {q m d : ℝ} (hq : 2 ≤ q) (hm : 0 < m) (hd : d = q*m) :
    d^2 ≤ 2*(d*(q-1))*(m+1) := Audit.profile_size hq hm hd

theorem incidence {N q m d u e D : ℝ} (hN : 0 < N) (hq : 2 ≤ q) (hm : 0 < m)
    (hd : d = q*m) (hu : 0 < u) (ht : 2*N ≤ (m+1)*u)
    (hi : d*(q-1)*(m+1)*u^2 ≤ N*(4*e + d*(q-1)*u))
    (hmax : 2*e ≤ u*D) :
    d^2*u ≤ 8*N*D := Audit.incidence hN hq hm hd hu ht hi hmax

end Interface

#print axioms Audit.zero_coeffs
#print axioms Audit.scale_foci
#print axioms Audit.extra_distance
#print axioms Audit.eliminate
#print axioms Audit.affine_hits
#print axioms Audit.three_hits
#print axioms Audit.profile_size
#print axioms Audit.incidence
