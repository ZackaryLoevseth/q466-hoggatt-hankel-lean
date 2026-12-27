module

public import Mathlib

/-! # Q466: scoped checked components, NOT the all-dimension theorem. -/

@[expose] public section


/-!
Partial formalization of "One-jump counterexamples to third-order Hankel
positivity for double Hoggatt transformations".
The definitions are the manuscript's factorial weights and one-jump input;
the theorem below proves the full d=1 branch for every t in [2,4].
The unbounded d>=2 proof, tail and polynomial certificates are not yet formalized.
-/
namespace OneJump
noncomputable section
open scoped BigOperators

def hoggatt (d n k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range d,
    ((Nat.factorial (n+i) : ℝ) * (Nat.factorial i : ℝ)) /
    ((Nat.factorial (k+i) : ℝ) * (Nat.factorial (n-k+i) : ℝ))

def input (t : ℝ) (m j : ℕ) : ℝ := t ^ (j-m)

def transform (d : ℕ) (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), hoggatt d n k * x k * y (n-k)

def hankel3 (z : ℕ → ℝ) (s : ℕ) : ℝ :=
  Matrix.det (Matrix.of (fun i j : Fin 3 => z (s+i.val+j.val)))

theorem input_positive (t : ℝ) (ht : 0 < t) (m j : ℕ) :
    0 < input t m j := by
  unfold input
  positivity

theorem input_ratio (t : ℝ) (ht : 0 < t) (m j : ℕ) :
    input t m (j+1) / input t m j = if j < m then 1 else t := by
  by_cases h : j < m
  · have h1 : j+1-m=0 := by omega
    have h2 : j-m=0 := by omega
    simp [input,h,h1,h2]
  · have h1 : j+1-m=(j-m)+1 := by omega
    have hn : t^(j-m) ≠ 0 := pow_ne_zero _ (ne_of_gt ht)
    rw [if_neg h, input, input, h1, pow_succ]
    field_simp

theorem input_logconvex (t : ℝ) (ht : 1 ≤ t) (m j : ℕ) :
    input t m (j+1) / input t m j ≤
      input t m (j+2) / input t m (j+1) := by
  have hp : 0 < t := by linarith
  rw [input_ratio t hp m j, show j+2=(j+1)+1 by omega, input_ratio t hp m (j+1)]
  split_ifs with h h' h'
  · rfl
  · exact ht
  · omega
  · rfl

theorem hankel3_expansion (z : ℕ → ℝ) (s : ℕ) :
    hankel3 z s =
      z s * z (s+2) * z (s+4) + 2 * z (s+1)*z (s+2)*z (s+3)
      - z s * (z (s+3))^2 - (z (s+1))^2*z (s+4) - (z (s+2))^3 := by
  unfold hankel3
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  ring

theorem hankel_condensation (a b c f g : ℝ) :
    c*(a*c*g+2*b*c*f-a*f^2-b^2*g-c^3) =
      (a*c-b^2)*(c*g-f^2)-(b*f-c^2)^2 := by ring

theorem dim1_entries (t : ℝ) :
    let z := transform 1 (input t 2) (input t 2)
    z 1 = 2 ∧ z 2 = 4 ∧ z 3 = 2*t+6 ∧
      z 4 = 2*t^2+8*t+6 ∧ z 5 = 2*t^3+10*t^2+20*t := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem dim1_hankel (t : ℝ) :
    hankel3 (transform 1 (input t 2) (input t 2)) 1 =
      -8*t*(t-1)^2 := by
  rw [hankel3_expansion]
  obtain ⟨h1,h2,h3,h4,h5⟩ := dim1_entries t
  norm_num at *
  rw [h1,h2,h3,h4,h5]
  ring

theorem dim1_strict_negative (t : ℝ) (ht : 2 ≤ t) (_ht' : t ≤ 4) :
    hankel3 (transform 1 (input t 2) (input t 2)) (2 * max 1 2 - 3) < 0 := by
  norm_num
  rw [dim1_hankel]
  have hpos : 0 < t := by linarith
  have ht1 : 0 < t-1 := by linarith
  have hs : 0 < (t-1)^2 := sq_pos_of_pos ht1
  nlinarith [mul_pos hpos hs]

end
end OneJump


namespace OneJump
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- On the interval [0,2], each higher power is bounded by a multiple
of the square. Used to certify the finite dimensions without approximations. -/
theorem pow_upper (u : ℝ) (h0 : 0 ≤ u) (h2 : u ≤ 2) (k : ℕ) :
    u^(k+2) ≤ 2^k * u^2 := by
  calc
    u^(k+2) = u^k*u^2 := by rw [pow_add]
    _ ≤ 2^k*u^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h2 _) (sq_nonneg _)

theorem d2_z1 (t : ℝ) :
    transform 2 (input t 2) (input t 2) 1 = (2 : ℝ) := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d2_z2 (t : ℝ) :
    transform 2 (input t 2) (input t 2) 2 = (5 : ℝ) := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d2_z3 (t : ℝ) :
    transform 2 (input t 2) (input t 2) 3 = (12 : ℝ) + (2 : ℝ) * t^1 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d2_z4 (t : ℝ) :
    transform 2 (input t 2) (input t 2) 4 = (20 : ℝ) + (20 : ℝ) * t^1 + (2 : ℝ) * t^2 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d2_z5 (t : ℝ) :
    transform 2 (input t 2) (input t 2) 5 = (100 : ℝ) * t^1 + (30 : ℝ) * t^2 + (2 : ℝ) * t^3 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d2_shifted (u : ℝ) :
    hankel3 (transform 2 (input (u+2) 2) (input (u+2) 2)) 1 =
      (-112 : ℝ) + (-260 : ℝ) * u^1 + (-154 : ℝ) * u^2 + (-10 : ℝ) * u^3 := by
  rw [hankel3_expansion]
  norm_num
  rw [d2_z1, d2_z2, d2_z3, d2_z4, d2_z5]
  ring

theorem d2_strict_negative (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 4) :
    hankel3 (transform 2 (input t (max 2 2)) (input t (max 2 2))) (2 * max 2 2 - 3) < 0 := by
  let u : ℝ := t-2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu2 : u ≤ 2 := by dsimp [u]; linarith
  have htu : t = u + 2 := by dsimp [u]; ring
  norm_num
  rw [htu, d2_shifted]
  have n1 : 0 ≤ u^1 := pow_nonneg hu0 _
  have n2 : 0 ≤ u^2 := pow_nonneg hu0 _
  have n3 : 0 ≤ u^3 := pow_nonneg hu0 _
  linarith only [n1, n2, n3]


theorem d3_z3 (t : ℝ) :
    transform 3 (input t 3) (input t 3) 3 = (22 : ℝ) := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d3_z4 (t : ℝ) :
    transform 3 (input t 3) (input t 3) 4 = (90 : ℝ) + (2 : ℝ) * t^1 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d3_z5 (t : ℝ) :
    transform 3 (input t 3) (input t 3) 5 = (350 : ℝ) + (70 : ℝ) * t^1 + (2 : ℝ) * t^2 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d3_z6 (t : ℝ) :
    transform 3 (input t 3) (input t 3) 6 = (980 : ℝ) + (980 : ℝ) * t^1 + (112 : ℝ) * t^2 + (2 : ℝ) * t^3 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d3_z7 (t : ℝ) :
    transform 3 (input t 3) (input t 3) 7 = (8232 : ℝ) * t^1 + (2352 : ℝ) * t^2 + (168 : ℝ) * t^3 + (2 : ℝ) * t^4 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d3_shifted (u : ℝ) :
    hankel3 (transform 3 (input (u+2) 3) (input (u+2) 3)) 3 =
      (-1962888 : ℝ) + (-4549896 : ℝ) * u^1 + (-2656912 : ℝ) * u^2 + (-137944 : ℝ) * u^3 + (8832 : ℝ) * u^4 + (560 : ℝ) * u^5 := by
  rw [hankel3_expansion]
  norm_num
  rw [d3_z3, d3_z4, d3_z5, d3_z6, d3_z7]
  ring

theorem d3_strict_negative (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 4) :
    hankel3 (transform 3 (input t (max 3 2)) (input t (max 3 2))) (2 * max 3 2 - 3) < 0 := by
  let u : ℝ := t-2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu2 : u ≤ 2 := by dsimp [u]; linarith
  have htu : t = u + 2 := by dsimp [u]; ring
  norm_num
  rw [htu, d3_shifted]
  have h4 : u^4 ≤ 4 * u^2 := by
    have hp := pow_upper u hu0 hu2 2
    norm_num at hp
    exact hp
  have h5 : u^5 ≤ 8 * u^2 := by
    have hp := pow_upper u hu0 hu2 3
    norm_num at hp
    exact hp
  have n1 : 0 ≤ u^1 := pow_nonneg hu0 _
  have n2 : 0 ≤ u^2 := pow_nonneg hu0 _
  have n3 : 0 ≤ u^3 := pow_nonneg hu0 _
  linarith only [h4, h5, n1, n2, n3]


theorem d4_z5 (t : ℝ) :
    transform 4 (input t 4) (input t 4) 5 = (1120 : ℝ) + (2 : ℝ) * t^1 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d4_z6 (t : ℝ) :
    transform 4 (input t 4) (input t 4) 6 = (7644 : ℝ) + (252 : ℝ) * t^1 + (2 : ℝ) * t^2 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d4_z7 (t : ℝ) :
    transform 4 (input t 4) (input t 4) 7 = (49392 : ℝ) + (10584 : ℝ) * t^1 + (420 : ℝ) * t^2 + (2 : ℝ) * t^3 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d4_z8 (t : ℝ) :
    transform 4 (input t 4) (input t 4) 8 = (232848 : ℝ) + (232848 : ℝ) * t^1 + (27720 : ℝ) * t^2 + (660 : ℝ) * t^3 + (2 : ℝ) * t^4 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d4_z9 (t : ℝ) :
    transform 4 (input t 4) (input t 4) 9 = (3293136 : ℝ) * t^1 + (914760 : ℝ) * t^2 + (65340 : ℝ) * t^3 + (990 : ℝ) * t^4 + (2 : ℝ) * t^5 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d4_shifted (u : ℝ) :
    hankel3 (transform 4 (input (u+2) 4) (input (u+2) 4)) 5 =
      (-4594109091840 : ℝ) + (-10578238110720 : ℝ) * u^1 + (-6059167704576 : ℝ) * u^2 + (-224671801536 : ℝ) * u^3 + (34426209888 : ℝ) * u^4 + (2191148064 : ℝ) * u^5 + (20549088 : ℝ) * u^6 + (176112 : ℝ) * u^7 := by
  rw [hankel3_expansion]
  norm_num
  rw [d4_z5, d4_z6, d4_z7, d4_z8, d4_z9]
  ring

theorem d4_strict_negative (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 4) :
    hankel3 (transform 4 (input t (max 4 2)) (input t (max 4 2))) (2 * max 4 2 - 3) < 0 := by
  let u : ℝ := t-2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu2 : u ≤ 2 := by dsimp [u]; linarith
  have htu : t = u + 2 := by dsimp [u]; ring
  norm_num
  rw [htu, d4_shifted]
  have h4 : u^4 ≤ 4 * u^2 := by
    have hp := pow_upper u hu0 hu2 2
    norm_num at hp
    exact hp
  have h5 : u^5 ≤ 8 * u^2 := by
    have hp := pow_upper u hu0 hu2 3
    norm_num at hp
    exact hp
  have h6 : u^6 ≤ 16 * u^2 := by
    have hp := pow_upper u hu0 hu2 4
    norm_num at hp
    exact hp
  have h7 : u^7 ≤ 32 * u^2 := by
    have hp := pow_upper u hu0 hu2 5
    norm_num at hp
    exact hp
  have n1 : 0 ≤ u^1 := pow_nonneg hu0 _
  have n2 : 0 ≤ u^2 := pow_nonneg hu0 _
  have n3 : 0 ≤ u^3 := pow_nonneg hu0 _
  linarith only [h4, h5, h6, h7, n1, n2, n3]


theorem d5_z7 (t : ℝ) :
    transform 5 (input t 5) (input t 5) 7 = (271656 : ℝ) + (924 : ℝ) * t^1 + (2 : ℝ) * t^2 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d5_z8 (t : ℝ) :
    transform 5 (input t 5) (input t 5) 8 = (3110184 : ℝ) + (121968 : ℝ) * t^1 + (1584 : ℝ) * t^2 + (2 : ℝ) * t^3 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d5_z9 (t : ℝ) :
    transform 5 (input t 5) (input t 5) 9 = (33637032 : ℝ) + (7474896 : ℝ) * t^1 + (339768 : ℝ) * t^2 + (2574 : ℝ) * t^3 + (2 : ℝ) * t^4 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d5_z10 (t : ℝ) :
    transform 5 (input t 5) (input t 5) 10 = (267227532 : ℝ) + (267227532 : ℝ) * t^1 + (32391216 : ℝ) * t^2 + (858858 : ℝ) * t^3 + (4004 : ℝ) * t^4 + (2 : ℝ) * t^5 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d5_z11 (t : ℝ) :
    transform 5 (input t 5) (input t 5) 11 = (6368922846 : ℝ) * t^1 + (1736978958 : ℝ) * t^2 + (122816694 : ℝ) * t^3 + (2004002 : ℝ) * t^4 + (6006 : ℝ) * t^5 + (2 : ℝ) * t^6 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d5_shifted (u : ℝ) :
    hankel3 (transform 5 (input (u+2) 5) (input (u+2) 5)) 7 =
      (-1291814569181822702720 : ℝ) + (-2962309267050639056320 : ℝ) * u^1 + (-1672500172309968719520 : ℝ) * u^2 + (-42381688341072346464 : ℝ) * u^3 + (12394443528042600288 : ℝ) * u^4 + (790356281840577936 : ℝ) * u^5 + (10802292861988056 : ℝ) * u^6 + (104308622427768 : ℝ) * u^7 + (158970547296 : ℝ) * u^8 + (301061552 : ℝ) * u^9 + (-9680 : ℝ) * u^10 := by
  rw [hankel3_expansion]
  norm_num
  rw [d5_z7, d5_z8, d5_z9, d5_z10, d5_z11]
  ring

theorem d5_strict_negative (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 4) :
    hankel3 (transform 5 (input t (max 5 2)) (input t (max 5 2))) (2 * max 5 2 - 3) < 0 := by
  let u : ℝ := t-2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu2 : u ≤ 2 := by dsimp [u]; linarith
  have htu : t = u + 2 := by dsimp [u]; ring
  norm_num
  rw [htu, d5_shifted]
  have h4 : u^4 ≤ 4 * u^2 := by
    have hp := pow_upper u hu0 hu2 2
    norm_num at hp
    exact hp
  have h5 : u^5 ≤ 8 * u^2 := by
    have hp := pow_upper u hu0 hu2 3
    norm_num at hp
    exact hp
  have h6 : u^6 ≤ 16 * u^2 := by
    have hp := pow_upper u hu0 hu2 4
    norm_num at hp
    exact hp
  have h7 : u^7 ≤ 32 * u^2 := by
    have hp := pow_upper u hu0 hu2 5
    norm_num at hp
    exact hp
  have h8 : u^8 ≤ 64 * u^2 := by
    have hp := pow_upper u hu0 hu2 6
    norm_num at hp
    exact hp
  have h9 : u^9 ≤ 128 * u^2 := by
    have hp := pow_upper u hu0 hu2 7
    norm_num at hp
    exact hp
  have n1 : 0 ≤ u^1 := pow_nonneg hu0 _
  have n2 : 0 ≤ u^2 := pow_nonneg hu0 _
  have n3 : 0 ≤ u^3 := pow_nonneg hu0 _
  have n10 : 0 ≤ u^10 := pow_nonneg hu0 _
  linarith only [h4, h5, h6, h7, h8, h9, n1, n2, n3, n10]


theorem d6_z9 (t : ℝ) :
    transform 6 (input t 6) (input t 6) 9 = (315814356 : ℝ) + (1472328 : ℝ) * t^1 + (6006 : ℝ) * t^2 + (2 : ℝ) * t^3 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d6_z10 (t : ℝ) :
    transform 6 (input t 6) (input t 6) 10 = (6079426353 : ℝ) + (263178630 : ℝ) * t^1 + (4294290 : ℝ) * t^2 + (10010 : ℝ) * t^3 + (2 : ℝ) * t^4 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d6_z11 (t : ℝ) :
    transform 6 (input t 6) (input t 6) 11 = (110394662664 : ℝ) + (25089696060 : ℝ) * t^1 + (1228166940 : ℝ) * t^2 + (11451440 : ℝ) * t^3 + (16016 : ℝ) * t^4 + (2 : ℝ) * t^5 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d6_z12 (t : ℝ) :
    transform 6 (input t 6) (input t 6) 12 = (1478619421136 : ℝ) + (1478619421136 : ℝ) * t^1 + (180949929160 : ℝ) * t^2 + (5061536480 : ℝ) * t^3 + (28316288 : ℝ) * t^4 + (24752 : ℝ) * t^5 + (2 : ℝ) * t^6 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d6_z13 (t : ℝ) :
    transform 6 (input t 6) (input t 6) 13 = (59413616740192 : ℝ) * t^1 + (15995973737744 : ℝ) * t^2 + (1118599562080 : ℝ) * t^3 + (18773698944 : ℝ) * t^4 + (65642304 : ℝ) * t^5 + (37128 : ℝ) * t^6 + (2 : ℝ) * t^7 := by
  norm_num [transform, hoggatt, input, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem d6_shifted (u : ℝ) :
    hankel3 (transform 6 (input (u+2) 6) (input (u+2) 6)) 9 =
      (-42127392544794856704531433146112 : ℝ) + (-96349059554199271583641304426272 : ℝ) * u^1 + (-53811368957293644227766225943056 : ℝ) * u^2 + (-871069071625396738349045593088 : ℝ) * u^3 + (468308102257601553101059883120 : ℝ) * u^4 + (29809555926723135471003319224 : ℝ) * u^5 + (475038308227577438796324444 : ℝ) * u^6 + (4957746339273582857171598 : ℝ) * u^7 + (12638045768219614404376 : ℝ) * u^8 + (28425738790035450864 : ℝ) * u^9 + (6578188134477960 : ℝ) * u^10 + (4079407088120 : ℝ) * u^11 + (7204753920 : ℝ) * u^12 + (-331240 : ℝ) * u^13 := by
  rw [hankel3_expansion]
  norm_num
  rw [d6_z9, d6_z10, d6_z11, d6_z12, d6_z13]
  ring

theorem d6_strict_negative (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 4) :
    hankel3 (transform 6 (input t (max 6 2)) (input t (max 6 2))) (2 * max 6 2 - 3) < 0 := by
  let u : ℝ := t-2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu2 : u ≤ 2 := by dsimp [u]; linarith
  have htu : t = u + 2 := by dsimp [u]; ring
  norm_num
  rw [htu, d6_shifted]
  have h4 : u^4 ≤ 4 * u^2 := by
    have hp := pow_upper u hu0 hu2 2
    norm_num at hp
    exact hp
  have h5 : u^5 ≤ 8 * u^2 := by
    have hp := pow_upper u hu0 hu2 3
    norm_num at hp
    exact hp
  have h6 : u^6 ≤ 16 * u^2 := by
    have hp := pow_upper u hu0 hu2 4
    norm_num at hp
    exact hp
  have h7 : u^7 ≤ 32 * u^2 := by
    have hp := pow_upper u hu0 hu2 5
    norm_num at hp
    exact hp
  have h8 : u^8 ≤ 64 * u^2 := by
    have hp := pow_upper u hu0 hu2 6
    norm_num at hp
    exact hp
  have h9 : u^9 ≤ 128 * u^2 := by
    have hp := pow_upper u hu0 hu2 7
    norm_num at hp
    exact hp
  have h10 : u^10 ≤ 256 * u^2 := by
    have hp := pow_upper u hu0 hu2 8
    norm_num at hp
    exact hp
  have h11 : u^11 ≤ 512 * u^2 := by
    have hp := pow_upper u hu0 hu2 9
    norm_num at hp
    exact hp
  have h12 : u^12 ≤ 1024 * u^2 := by
    have hp := pow_upper u hu0 hu2 10
    norm_num at hp
    exact hp
  have n1 : 0 ≤ u^1 := pow_nonneg hu0 _
  have n2 : 0 ≤ u^2 := pow_nonneg hu0 _
  have n3 : 0 ≤ u^3 := pow_nonneg hu0 _
  have n13 : 0 ≤ u^13 := pow_nonneg hu0 _
  linarith only [h4, h5, h6, h7, h8, h9, h10, h11, h12, n1, n2, n3, n13]


end
end OneJump



namespace OneJump
noncomputable section

/-- The complete finite-dimension part of Theorem 1 (all real t in [2,4]). -/
theorem dim_one_to_six (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 6)
    (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 4) :
    hankel3 (transform d (input t (max d 2)) (input t (max d 2))) (2 * max d 2 - 3) < 0 := by
  interval_cases d
  · exact dim1_strict_negative t ht ht'
  · exact d2_strict_negative t ht ht'
  · exact d3_strict_negative t ht ht'
  · exact d4_strict_negative t ht ht'
  · exact d5_strict_negative t ht ht'
  · exact d6_strict_negative t ht ht'

/-- The quadratic form of a three by three real Hankel matrix for v=(A,-B,w). -/
def qform (a b c f g A B w : ℝ) : ℝ :=
  a*A^2 - 2*b*A*B + 2*c*A*w + c*B^2 - 2*f*B*w + g*w^2

/-- Complete-square identity for the leading 2x2 block.
The proof uses only ring normalization; no unverified matrix positivity hypothesis. -/
theorem complete_square_identity (a b c f g A B w : ℝ) :
    a*(a*c-b^2)*qform a b c f g A B w =
      (a*c-b^2)*(a*A-b*B+c*w)^2 +
        ((a*c-b^2)*B+(b*c-a*f)*w)^2 +
        a*(a*c*g+2*b*c*f-a*f^2-b^2*g-c^3)*w^2 := by
  unfold qform
  ring

/-- The manuscript's reduction: given a positive leading block, any negative
quadratic form at v=(A,-B,w) forces negative determinant. -/
theorem determinant_negative_of_qform (a b c f g A B w : ℝ)
    (ha : 0 < a) (hminor : 0 < a*c-b^2)
    (hq : qform a b c f g A B w < 0) :
    a*c*g+2*b*c*f-a*f^2-b^2*g-c^3 < 0 := by
  by_contra hn
  have hdet : 0 ≤ a*c*g+2*b*c*f-a*f^2-b^2*g-c^3 := le_of_not_gt hn
  have h1 : 0 ≤ (a*c-b^2)*(a*A-b*B+c*w)^2 := mul_nonneg hminor.le (sq_nonneg _)
  have h2 := sq_nonneg ((a*c-b^2)*B+(b*c-a*f)*w)
  have h3 : 0 ≤ a*(a*c*g+2*b*c*f-a*f^2-b^2*g-c^3)*w^2 :=
    mul_nonneg (mul_nonneg ha.le hdet) (sq_nonneg _)
  have h4 : a*(a*c-b^2)*qform a b c f g A B w < 0 :=
    mul_neg_of_pos_of_neg (mul_pos ha hminor) hq
  linarith [complete_square_identity a b c f g A B w]

end
end OneJump


namespace OneJump
open scoped BigOperators
noncomputable section
/-- The exact tail majorant in the paper, where k=1-r. -/
def L (K : ℝ) (k j : ℕ) : ℝ :=
  2*K*4^j / ((3/2:ℝ)^(Nat.choose j 2) * (2:ℝ)^(Nat.choose (j+k) 2))

def ratio (k j : ℕ) : ℝ := 4 / ((3/2:ℝ)^j * (2:ℝ)^(j+k))

theorem L_nonneg (K : ℝ) (hK : 0 ≤ K) (k j : ℕ) : 0 ≤ L K k j := by
  unfold L
  positivity

theorem ratio_nonneg (k j : ℕ) : 0 ≤ ratio k j := by unfold ratio; positivity

theorem ratio_step (k j : ℕ) (K : ℝ) :
    L K k (j+1) = L K k j * ratio k j := by
  have h1 : (j+1).choose 2 = j.choose 2 + j := by
    simpa only [Nat.choose_one_right, Nat.add_comm] using (Nat.choose_succ_succ j 1)
  have h2 : (j+1+k).choose 2 = (j+k).choose 2 + (j+k) := by
    rw [show j+1+k=j+k+1 by omega]
    simpa only [Nat.choose_one_right, Nat.add_comm] using (Nat.choose_succ_succ (j+k) 1)
  unfold L ratio
  rw [h1,h2, pow_succ,pow_add,pow_add]
  field_simp <;> ring

theorem ratio_anti (k j : ℕ) (hj : 5 ≤ j) : ratio k j ≤ ratio k 5 := by
  unfold ratio
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply mul_le_mul
  · exact pow_le_pow_right₀ (by norm_num) hj
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  all_goals positivity

theorem ratio_lt_one (k : ℕ) : ratio k 5 < 1 := by
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  unfold ratio
  rw [pow_add]
  apply (div_lt_iff₀ (by positivity)).2
  norm_num
  nlinarith

theorem L_geometric (K : ℝ) (hK : 0 ≤ K) (k n : ℕ) :
    L K k (5+n) ≤ L K k 5 * (ratio k 5)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 5+(n+1)=5+n+1 by omega, ratio_step, pow_succ]
    calc
      _ ≤ (L K k 5 * ratio k 5 ^ n) * ratio k (5+n) :=
        mul_le_mul_of_nonneg_right ih (ratio_nonneg _ _)
      _ ≤ (L K k 5 * ratio k 5 ^ n) * ratio k 5 := mul_le_mul_of_nonneg_left (ratio_anti k _ (by omega)) (by
        exact mul_nonneg (L_nonneg _ hK _ _) (pow_nonneg (ratio_nonneg _ _) _))
      _ = _ := by ring

theorem L_tail (K : ℝ) (hK : 0 ≤ K) (k N : ℕ) :
    (∑ j ∈ Finset.range N, L K k (5+j)) ≤ L K k 5 / (1-ratio k 5) := by
  have hr := ratio_lt_one k
  have hr0 := ratio_nonneg k 5
  calc
    _ ≤ ∑ j ∈ Finset.range N, L K k 5 * (ratio k 5)^j :=
      Finset.sum_le_sum fun j hj => L_geometric K hK k j
    _ = L K k 5 * (∑ j ∈ Finset.range N, (ratio k 5)^j) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [← mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (L_nonneg K hK k 5)
      rw [geom_sum_eq (ne_of_lt hr)]
      have hh : (ratio k 5)^N ≥ 0 := pow_nonneg hr0 _
      have pos : 0 < 1-ratio k 5 := sub_pos.mpr hr
      have eq : ((ratio k 5)^N-1)/(ratio k 5-1) = (1-(ratio k 5)^N)/(1-ratio k 5) := by
        have hn : ratio k 5-1 ≠ 0 := ne_of_lt (sub_neg.mpr hr)
        field_simp [hn, ne_of_gt pos] <;> ring
      rw [eq]
      exact div_le_div_of_nonneg_right (by linarith) pos.le

theorem tail_minus_three (N : ℕ) :
    (∑ j ∈ Finset.range N, L 64 4 (5+j)) ≤ 1/30201984 := by
  have h := L_tail 64 (by norm_num) 4 N
  norm_num [L,ratio,Nat.choose] at h ⊢
  exact h

theorem tail_minus_one (N : ℕ) :
    (∑ j ∈ Finset.range N, L (3/2) 2 (5+j)) ≤ 1/39204 := by
  have h := L_tail (3/2) (by norm_num) 2 N
  norm_num [L,ratio,Nat.choose] at h ⊢
  exact h

theorem tail_one (N : ℕ) :
    (∑ j ∈ Finset.range N, L 1 0 (5+j)) ≤ 2048/58077 := by
  have h := L_tail 1 (by norm_num) 0 N
  norm_num [L,ratio,Nat.choose] at h ⊢
  exact h

theorem Q_tail_bound (a b c : ℝ)
    (ha : a ≤ 1/30201984) (hb : b ≤ 1/39204) (hc : c ≤ 2048/58077) :
    1600*a+4880*b+256*c ≤ 124897710871/13647049614 ∧
    (124897710871/13647049614 : ℝ) < 10 := by
  constructor
  · linarith
  · norm_num

end
end OneJump


namespace OneJump
open scoped BigOperators
noncomputable section

/-- Phi_1(j) in the paper's product formula, reindexed by e=j-l;
the extra e=0 factor is 1. -/
def phiPos (d j : ℕ) : ℝ :=
  ∏ e ∈ Finset.range j, ((2*(d:ℝ)+(j-e:ℕ))/(d+(j-e:ℕ)))^e

/-- Phi_1(-h) in the paper, reindexed by e=l+h; the e=0 factor is 1. -/
def phiNeg (d h : ℕ) : ℝ :=
  ∏ e ∈ Finset.range (h+1), ((2*(d:ℝ)+(e:ℝ)-h)/((d:ℝ)+e-h))^e

theorem phiPos_lower (d j : ℕ) (hd : 0 < d) (hj : j ≤ d+1) :
    (3/2:ℝ)^(j.choose 2) ≤ phiPos d j := by
  have hsum : (∑ e ∈ Finset.range j, e) = j.choose 2 := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum, phiPos]
  apply Finset.prod_le_prod₀
  · intro i hi
    positivity
  · intro e he
    by_cases he0 : e=0
    · simp [he0]
    have hle : j-e ≤ d := by omega
    have hden : 0 < ((d:ℝ)+(j-e:ℕ)) := by positivity
    have hbase : (3/2:ℝ) ≤ (2*(d:ℝ)+(j-e:ℕ))/(d+(j-e:ℕ)) := by
      apply (le_div_iff₀ hden).2
      have hleR : ((j-e:ℕ):ℝ) ≤ d := by exact_mod_cast hle
      linarith
    exact pow_le_pow_left₀ (by norm_num) hbase _

theorem phiNeg_lower (d h : ℕ) (hh : h ≤ d) :
    (2:ℝ)^((h+1).choose 2) ≤ phiNeg d h := by
  have hsum : (∑ e ∈ Finset.range (h+1), e) = (h+1).choose 2 := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum, phiNeg]
  apply Finset.prod_le_prod₀
  · intro i hi
    positivity
  · intro e he
    by_cases he0 : e=0
    · simp [he0]
    have hmem := Finset.mem_range.mp he
    have hed : e ≤ h := by omega
    have hp : 0 < (e:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero he0)
    have hhR : (h:ℝ) ≤ d := by exact_mod_cast hh
    have heR : (e:ℝ) ≤ h := by exact_mod_cast hed
    have hden : 0 < ((d:ℝ)+e-h) := by linarith
    have hbase : (2:ℝ) ≤ (2*(d:ℝ)+(e:ℝ)-h)/((d:ℝ)+e-h) := by
      apply (le_div_iff₀ hden).2
      linarith
    exact pow_le_pow_left₀ (by norm_num) hbase _

/-- Algebraic step from the exact denominator bounds to the paper's L_j,
with h=j-r, K an upper bound on Phi_2(r), and t≤4. -/
theorem term_majorant (d j h : ℕ) (hd : 0<d) (hj : j≤d+1) (hh : h≤d)
    (t K phi2 : ℝ) (ht0 : 0≤t) (ht4 : t≤4) (hphi : 0≤phi2) (hK : phi2≤K) :
    2*phi2*t^j/(phiPos d j*phiNeg d h) ≤
      2*K*4^j/((3/2:ℝ)^(j.choose 2)*2^((h+1).choose 2)) := by
  have hl := phiPos_lower d j hd hj
  have hr := phiNeg_lower d h hh
  have hpl : 0 < (3/2:ℝ)^(j.choose 2) := by positivity
  have hpr : 0 < (2:ℝ)^((h+1).choose 2) := by positivity
  have hpos : 0<phiPos d j := lt_of_lt_of_le hpl hl
  have hnpos : 0<phiNeg d h := lt_of_lt_of_le hpr hr
  have hnum : 2*phi2*t^j ≤ 2*K*4^j := by
    apply mul_le_mul
    · linarith
    · exact pow_le_pow_left₀ ht0 ht4 _
    · exact pow_nonneg ht0 _
    · linarith
  have hden : (3/2:ℝ)^(j.choose 2)*2^((h+1).choose 2) ≤ phiPos d j*phiNeg d h :=
    mul_le_mul hl hr (by positivity) hpos.le
  calc
    _ ≤ (2*K*4^j)/(phiPos d j*phiNeg d h) :=
      div_le_div_of_nonneg_right hnum (mul_nonneg hpos.le hnpos.le)
    _ ≤ _ := div_le_div_of_nonneg_left (by have hk0 := hphi.trans hK; positivity) (mul_pos hpl hpr) hden

end
end OneJump


namespace OneJump
noncomputable section

/-- Manuscript product expression for Phi_2(-3). It is legitimate when d≥7. -/
def phi2minus3 (d : ℝ) : ℝ :=
  ((3*d-2)/(2*d-2))*((3*d-1)/(2*d-1))^2*((3*d)/(2*d))^3

/-- All three factors have bases in [0,2]. -/
theorem phi2minus3_bounds (d : ℝ) (hd : 7≤d) :
    0≤phi2minus3 d ∧ phi2minus3 d≤64 := by
  have h0 : 0<2*d-2 := by linarith
  have h1 : 0<2*d-1 := by linarith
  have h2 : 0<2*d := by linarith
  have n0 : 0≤(3*d-2)/(2*d-2) := div_nonneg (by linarith) h0.le
  have n1 : 0≤(3*d-1)/(2*d-1) := div_nonneg (by linarith) h1.le
  have n2 : 0≤(3*d)/(2*d) := div_nonneg (by linarith) h2.le
  have b0 : (3*d-2)/(2*d-2)≤2 := (div_le_iff₀ h0).2 (by linarith)
  have b1 : (3*d-1)/(2*d-1)≤2 := (div_le_iff₀ h1).2 (by linarith)
  have b2 : (3*d)/(2*d)≤2 := (div_le_iff₀ h2).2 (by linarith)
  refine ⟨mul_nonneg (mul_nonneg n0 (pow_nonneg n1 _)) (pow_nonneg n2 _),?_⟩
  unfold phi2minus3
  calc
    _ ≤ (2:ℝ)*(2:ℝ)^2*(2:ℝ)^3 := by
      have h01 : ((3*d-2)/(2*d-2))*((3*d-1)/(2*d-1))^2 ≤ 2*2^2 :=
        mul_le_mul b0 (pow_le_pow_left₀ n1 b1 _) (pow_nonneg n1 _) (by norm_num)
      exact mul_le_mul h01 (pow_le_pow_left₀ n2 b2 _) (pow_nonneg n2 _) (by norm_num)
    _ = 64 := by norm_num

theorem phi2minus1 (d : ℝ) (hd : 0<d) : (3*d)/(2*d)=3/2 := by
  field_simp

theorem coefficient_bounds (t : ℝ) (ht : 2≤t) (ht' : t≤4) :
    (4*t+24)^2≤1600 ∧ (5*t+40)^2+32*(4*t+24)≤4880 ∧
    -2*(4*t+24)*(5*t+40)<0 ∧ -32*(5*t+40)<0 := by
  have ha : 0<4*t+24 := by linarith
  have hb : 0<5*t+40 := by linarith
  have aupper : 4*t+24≤40 := by linarith
  have bupper : 5*t+40≤60 := by linarith
  have haa := pow_le_pow_left₀ ha.le aupper 2
  have hbb := pow_le_pow_left₀ hb.le bupper 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at haa; exact haa
  · norm_num at hbb; linarith
  · exact mul_neg_of_neg_of_pos (by linarith) hb
  · linarith
end
end OneJump



namespace OneJump
open scoped BigOperators
noncomputable section

/-- Index k=1-r, so k=0,1,2,3,4 corresponds to r=1,0,-1,-2,-3.
The exact five product expressions in the paper, not a numerical approximation. -/
def phi2 (d : ℕ) (k : ℕ) : ℝ :=
  if k=0 ∨ k=1 then 1 else
  if k=2 then (3*(d:ℝ))/(2*(d:ℝ)) else
  if k=3 then ((3*(d:ℝ)-1)/(2*(d:ℝ)-1))*((3*(d:ℝ))/(2*(d:ℝ)))^2
  else phi2minus3 d

/-- Half-sum omitted j≥5; the factor two accounts for reflection j↦r-j.
The count is d+r-4=d+1-k-4, with empty interval if the endpoint is <5. -/
def omitted (d : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (d+1-k-4),
    2*phi2 d k*t^(5+i)/(phiPos d (5+i)*phiNeg d (5+i+k-1))

theorem phi2_pos (d k : ℕ) (hd : 7≤d) (hk : k≤4) : 0≤phi2 d k := by
  have h : (7:ℝ)≤d := by exact_mod_cast hd
  interval_cases k <;> simp [phi2]
  · positivity
  · apply mul_nonneg
    · apply div_nonneg <;> linarith
    · positivity
  · exact (phi2minus3_bounds d h).1

theorem omitted_nonneg (d : ℕ) (t : ℝ) (k : ℕ)
    (hd : 7≤d) (ht : 0≤t) (hk : k≤4) : 0≤omitted d t k := by
  unfold omitted
  apply Finset.sum_nonneg
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hpos : 0<phiPos d (5+i) := lt_of_lt_of_le (by positivity)
    (phiPos_lower d _ (by omega) (by omega))
  have hneg : 0<phiNeg d (5+i+k-1) := lt_of_lt_of_le (by positivity)
    (phiNeg_lower d _ (by omega))
  exact div_nonneg (by have h := phi2_pos d k hd hk; positivity) (mul_nonneg hpos.le hneg.le)

/-- Exact omitted terms of the manuscript's normalized central-term formula
are majorized by the previously checked L_j, for every order d≥7. -/
theorem omitted_le_L (d : ℕ) (t K : ℝ) (k : ℕ)
    (hd : 7≤d) (ht : 0≤t) (ht4 : t≤4) (hk : k≤4)
    (hK : phi2 d k ≤ K) :
    omitted d t k ≤ ∑ i ∈ Finset.range (d+1-k-4), L K k (5+i) := by
  unfold omitted
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := term_majorant d (5+i) (5+i+k-1) (by omega) (by omega)
    (by omega) t K (phi2 d k) ht ht4 (phi2_pos d k hd hk) hK
  unfold L
  rw [show 5+i+k-1+1=5+i+k by omega] at h
  exact h

theorem omitted_minus3 (d : ℕ) (t : ℝ) (hd : 7≤d) (ht : 0≤t) (ht4 : t≤4) :
    omitted d t 4 ≤ 1/30201984 := by
  have h : (7:ℝ)≤d := by exact_mod_cast hd
  apply le_trans (omitted_le_L d t 64 4 hd ht ht4 (by omega) ?_)
    (tail_minus_three (d+1-4-4))
  simpa [phi2] using (phi2minus3_bounds d h).2

theorem omitted_minus1 (d : ℕ) (t : ℝ) (hd : 7≤d) (ht : 0≤t) (ht4 : t≤4) :
    omitted d t 2 ≤ 1/39204 := by
  have h : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  apply le_trans (omitted_le_L d t (3/2) 2 hd ht ht4 (by omega) ?_)
    (tail_minus_one (d+1-2-4))
  simp [phi2,phi2minus1 d h]

theorem omitted_plus1 (d : ℕ) (t : ℝ) (hd : 7≤d) (ht : 0≤t) (ht4 : t≤4) :
    omitted d t 0 ≤ 2048/58077 := by
  apply le_trans (omitted_le_L d t 1 0 hd ht ht4 (by omega) ?_)
    (tail_one (d+1-0-4))
  simp [phi2]

/-- Exact coefficients of Z_-3,Z_-2,Z_-1,Z_0,Z_1 in the specified Q. -/
def normalizedQ (t a b c f g : ℝ) : ℝ :=
  (4*t+24)^2*a - 2*(4*t+24)*(5*t+40)*b +
  ((5*t+40)^2+32*(4*t+24))*c - 32*(5*t+40)*f + 256*g

/-- Actual omitted half-sum of formula (1) yields the strict error <10.
The exact identity of formula (1) with normalized Hoggatt entries remains
a separate obligation. This theorem needs no assumed majorant per term. -/
theorem normalized_actual_tail_bound (d : ℕ) (t : ℝ)
    (hd : 7≤d) (ht : 2≤t) (ht4 : t≤4) :
    normalizedQ t (omitted d t 4) (omitted d t 3) (omitted d t 2)
      (omitted d t 1) (omitted d t 0) < 10 := by
  have ht0 : 0≤t := by linarith
  obtain ⟨ha,hc,hb,hf⟩ := coefficient_bounds t ht ht4
  have a0 := omitted_nonneg d t 4 hd ht0 (by omega)
  have b0 := omitted_nonneg d t 3 hd ht0 (by omega)
  have c0 := omitted_nonneg d t 2 hd ht0 (by omega)
  have f0 := omitted_nonneg d t 1 hd ht0 (by omega)
  have ah := omitted_minus3 d t hd ht0 ht4
  have ch := omitted_minus1 d t hd ht0 ht4
  have gh := omitted_plus1 d t hd ht0 ht4
  have qa := mul_le_mul_of_nonneg_right ha a0
  have qc := mul_le_mul_of_nonneg_right hc c0
  have qb := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hb) b0
  have qf := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hf) f0
  obtain ⟨h,strict⟩ := Q_tail_bound _ _ _ ah ch gh
  unfold normalizedQ
  linarith [qa,qc,qb,qf,h,strict]

end
end OneJump


namespace OneJump
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Exact 41×7 ledger from the frozen manuscript's output/large.txt. -/
def largeCoefficients : List (List ℤ) := [
  [-2705555190139788677850914492784127267307520000, -27985331296164073543049257452148720800890880000, -99428520982969923910977380963019035466792960000, -171656661603994207904453365485888502455336960000, -157574101169259080834823951662242376208875520000, -74195036748664339078913879514987130225950720000, -14128798627020534373501156845768304817602560000],
  [-17297552639474508616339140537289097386917888000, -179024892100772109637709641625634429481254912000, -636137935915352781966851097452579211920277504000, -1098180924966699756113567173024555693227638784000, -1007875325465617454729034808133577927963967488000, -474394024534583188285200412756550613580382208000, -90288662843956573108847914073462231242113024000],
  [-53862657464937112589242463673166084574281728000, -557801173270758195143603617430413268207271936000, -1982330535531146990161775194200239017945989120000, -3421921857495763448881466335613045939852279808000, -3139842895504497435109439650254402074802388992000, -1477325969272254746939147725231530955430166528000, -281011705614504876224626582168040309293842432000],
  [-108848137453364994621626035396905269854501601280, -1127934758297423150213775471351299097089928069120, -4009044426375444160582506524416039082939740323840, -6919978646806967940882573738798901853418883645440, -6348096900766063089554653910145471804077695303680, -2985667210066249816709206603199646805443194388480, -567588565403708956830585339380194266386257674240],
  [-160486333014715795613063754892712826731765956608, -1664106352414988207319663287745602210203195932672, -5915612572628959563558132777466389432641764982784, -10210144319799849593896138757572168016013268353024, -9364132679380890964634319526669893635859900530688, -4402385251452729072253951009999522096501361737728, -836400298922352322595211069555861759646544953344],
  [-184014596344052071590417000284563786926517125120, -1909344699437407930807660760963057637787403550720, -6788382454981710295895441371558443552251150598144, -11715614861904246802888130890692426797555178799104, -10742205084126578634827455674091709278116403740672, -5048118357994650758105266267961855191451317567488, -958470879024967172803966993892633992266698981376],
  [-170788677351365165879591620509627630134910517248, -1773329623239229321739968189938184102089439838208, -6305744349252068029908994560691372294467263397888, -10881783299247223758523222826653923265116452683776, -9975088496102395532817952368241434006682035290112, -4685556504507565791306795612606796164432597614592, -889043087941097835700672433715685871448729059328],
  [-131868188370263215177433175841311940308715438080, -1370182277185961193785233939407074432033155448832, -4872948538504396095728864892161897272987116109824, -8408503696675301565636953190538531322883433562112, -7705826933982590660333908567619683759458720153600, -3617966067918181089215634579085159611439037546496, -686004449826302286959179173745061575973998166016],
  [-86392465751393551306794727431122378573846937600, -898321890977026701892369931627891165279658442752, -3195315631010110291555420816424649172277960638464, -5513178278239991079936128225094420883572818706432, -5051051392347797539557043050522150157232872882176, -2370391441396738128096718488239336644151932354560, -449129401300579900104752721810909475650718924800],
  [-48742593073595242103846319661034156346222575616, -507215792726345744905648580747841980467425312768, -1804449020005484369427400266751368154478231420928, -3113095251462065195359579984807998020804413489152, -2851324219559131845022937601392725057604035805184, -1337426410314075726416988091425588459662670299136, -253220002182737474530500885552781032721873895424],
  [-23955794051549946251204988989674909606592118784, -249478590647580479031930679612261733082243006464, -887681200473081032168055315672151712464456122368, -1531307534424581723938126336708214291198960992256, -1402123043404403075159477917852080519663419654144, -657334033154276667042056779128624079533416382464, -124359280882890937676718858211259835535027339264],
  [-10348938409708195926618621533364011856390258688, -107861878857573351936364422466946000575816269824, -383853489182027890841413960192246473737417785344, -662104470918984130169606611504321190925511426048, -606058648929707767157374394781202119993688326144, -283976728166704507745521965823616502046230839296, -53681619335151005416748447524380400663425712128],
  [-3958102228631116775805850456830272876778094592, -41287625272187216223307644305019614784092372992, -146957964176971532013216349988075233938138726400, -253459020102616525284857928749507466802117476352, -231929001345331353379819743009425453737581740032, -108613141463936408791392313741429902815836241920, -20514565231929168878680366484853024259334733824],
  [-1348016546912405489460629731642389431690723328, -14073446331207837652073993543960546432142802944, -50101577051540797787646984720993521651584729088, -86400751725361292512564785066946679385096454144, -79034840349772201648521763170655807130073300992, -36990987459705027634839647651524712690137169920, -6980696442940680349286478962501528724787167232],
  [-410718992220353865658716920356680013482164224, -4291749548266224077880570122244418810383171584, -15281468238755029406714934196206770849133035520, -26349995615012981127630028820715152180947320832, -24095157185877791483352702240580599812620025856, -11270615315804849908075989415636886792617590784, -2124998406023627234572036254628847933841211392],
  [-112373041486309448668582275972832220157575168, -1175299281630366870642646294707700769735311360, -4185632487035504719503318947537278403303833600, -7216451048233049745683482747581671212436488192, -6596525829242318326351100459713582542734098432, -3083641002994922521706723142140130510695563264, -580854900640030373496300619490127803009466368],
  [-27691080248253207293996358697652179183992832, -289891713955319443692115831871417210582466560, -1032600982115683709217118381433113694441635840, -1780081670794093449106225401301488526260142080, -1626551966218288834153099445267928678608994304, -759865961386845037097691022110594969727795200, -142994004983780805315878901162139004584067072],
  [-6160038086863031047922415212635079315357696, -64550872601401876849591420534825692432007168, -229977436909866891352348764966809062692655104, -396401305739012527150770094264327779598204928, -362070674692075890887620387954946590888329216, -169033338322785292167560544426830528084443136, -31777060702628262464508840568100177249107968],
  [-1239208073001018621432627744595473912070144, -12998686338084094958305308228608407361306624, -46320293313884369219052484321933888664373248, -79829086945026413506205757087234169469517824, -72885869602880956010993424294443939400630272, -34003328033104161774751117235873089150976000, -6385665746373385207019118870053921878736896],
  [-225706438948614043911312865070909929488384, -2370008189305919011389558494348902910951424, -8447200999506933902718278868109938156384256, -14555937786200422884538590867831447930208256, -13284331549194895730758593720419531914313728, -6193064089448236937637118041054950403866624, -1161758756952956739671529704380848153755648],
  [-37246865545462224544244200340510227202048, -391526296605993331981866643027901704781824, -1395781900588393624546789428171570530052096, -2404804830336161022993403095395531305533440, -2193764016089132351190333729161525732818944, -1021955240999579766145826001510868590067712, -191491457619490012436385691948540587048960],
  [-5570361746383378758087860422196003799040, -58618547595142936744991628726384363929600, -209020029703945553055535850522858585845760, -360066252238832710943287444424734455726080, -328319022167710944786465250115369390735360, -152827676692912434323381244465854804787200, -28602730011213298417074324076911584542720],
  [-754786846415434915478103053644359761920, -7951921586789918716030343847060764672000, -28361149680229153482468538936397413447680, -48848117529669048582700823270807158374400, -44520268915097362355866529096763896709120, -20706905914139567780355631991193576079360, -3870692438737970278843818858413052887040],
  [-92599042839163744122027916167251558400, -976712130736496364127927750970623426560, -3484335537071023703525195100513148293120, -6000267579356700807966073127128460328960, -5465997268294953461093970383955037224960, -2540184862693696365818217878922553589760, -474226682232230685545989190266802995200],
  [-10273290398971975475477173109776023552, -108492255930833961197568221713228873728, -387129814534456374886378660735766255616, -666547320940356858697079296804109008896, -606891285146516078513259167535168110592, -281794065153141246924614754908089024512, -52538552161799492345418577158184206336],
  [-1028923534156705498687625902705213440, -10879745325872775096980493365537341440, -38831488689129724746806932805246754816, -66846567083612434420647680172278808576, -60832009371256820095031248482044018688, -28220466297996791134470683741993828352, -5254283997725858602826060941421051904],
  [-92816022322212276131228079441641472, -982704653187274901715564214637985792, -3508316722536874708827076283689684992, -6038254981689353695619868136882274304, -5491985595987495777042395596319981568, -2545411707026943498502794702812479488, -473246125008010693144285315375890432],
  [-7518611711794700390368184242667520, -79711460656025665865587671534993408, -284649325822419104100911785582780416, -489820760114458031543747004345090048, -445257748994383968976656333193543680, -206168240571357823737127684403625984, -38274194491772486682173737280077824],
  [-544881326025028555870286414151680, -5784787024193316221656310330195968, -20663011867219022040345848587227136, -35549353922621691778827968192217088, -32296357706883123129228904290156544, -14939288075699749461805549235077120, -2769134332408117787935361984430080],
  [-35163537545256818327598804107264, -373852542336714758423851775229952, -1335754991135683142688865144922112, -2297589991618765787410942328373248, -2086088730996948074605847859757056, -963960126578276505950963284312064, -178392460247120160743046222053376],
  [-2009091194974789311953936121856, -21391955028339097053860209197056, -76454074186177955294835758723072, -131477205954005723089226216996864, -119299791735110616393966685945856, -55067982252185130556907014455296, -10174011395565207405650936528896],
  [-100902429337960016494424358912, -1076011668474957817650847481856, -3846754049238258381399288487936, -6613703408552461786083056156672, -5997263632268692797645265371136, -2765211849176587158645680635904, -509997695408766871671778967552],
  [-4414540016051259127143661568, -47150644286279175878801195008, -168614946539511096774415134720, -289829818195436828046265745408, -262639828711970206598365544448, -120957716188609894341072650240, -22268448967617472491866750976],
  [-166333595862065691661238272, -1779475796453804462883700736, -6365541716402472349660270592, -10938938416341338984772141056, -9905840491850999010408562688, -4556624820336531108060200960, -837307019371988632547688448],
  [-5317948901452714138566656, -56988890379082514182782976, -203925864251869708358789120, -350349030052394216455323648, -317033288580828818140872704, -145651929076884119337762816, -26712210117670542877032448],
  [-141448494159982642266112, -1518459512650281268183040, -5435359534622662939176960, -9335584974249254439682048, -8441547116689354201202688, -3873223564116710390235136, -708898077833660487892992],
  [-3045523078500070227968, -32753031958264777031680, -117279954216107568793600, -201380498962313894379520, -181954524246480210804736, -83374147256622036090880, -15227345807414408019968],
  [-50996504308590772224, -549467027902237212672, -1968183361412183699456, -3378587067445407219712, -3050235966865101062144, -1395719164633537183744, -254351690189262487552],
  [-623047923294109696, -6726083406242103296, -24101406632911706112, -41360264018824708096, -37309720863584698368, -17047464055182131200, -3099563507318882304],
  [-4940287293587456, -53439407395864576, -191559081345224704, -328632319711412224, -296194083243261952, -135133650481709056, -24511330565292032],
  [-19079995031552, -206817153826816, -741640711993344, -1271928799477760, -1145362245697536, -521740440240128, -94401064304640]
]

def lc (i : Fin 41) (j : Fin 7) : ℤ :=
  ((largeCoefficients.getD i.val []).getD j.val 0)

theorem lc_neg : ∀ (i : Fin 41) (j : Fin 7), lc i j < 0 := by decide

/-- Homogeneous form of the v-polynomial: μ/λ=v; λ+μ=1.
This directly handles t=4 (λ=0, μ=1), without a limit. -/
def clearedHom (w l m : ℝ) : ℝ :=
  ∑ i : Fin 41, ∑ j : Fin 7,
    (lc i j : ℝ)*w^i.val*m^j.val*l^(6-j.val)

theorem clearedHom_negative (w l m : ℝ) (hw : 0 ≤ w) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hs : l + m = 1) : clearedHom w l m < 0 := by
  unfold clearedHom
  have coeff : ∀ (i : Fin 41) (j : Fin 7), (lc i j : ℝ)<0 := by
    intro i j; exact_mod_cast lc_neg i j
  have term_nonpos : ∀ (i : Fin 41) (j : Fin 7),
    (lc i j : ℝ)*w^i.val*m^j.val*l^(6-j.val) ≤ 0 := by
    intro i j
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (coeff i j).le (pow_nonneg hw _))
        (pow_nonneg hm _)) (pow_nonneg hl _)
  apply Finset.sum_neg'
  · intro i _
    exact Finset.sum_nonpos (fun j _ => term_nonpos i j)
  · refine ⟨0,Finset.mem_univ _,?_⟩
    apply Finset.sum_neg'
    · intro j _; exact term_nonpos 0 j
    · by_cases hp : 0 < l
      · refine ⟨0,Finset.mem_univ _,?_⟩
        simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero]
        exact mul_neg_of_neg_of_pos (coeff 0 0) (pow_pos hp _)
      · have hp' : 0 < m := by linarith
        refine ⟨6,Finset.mem_univ _,?_⟩
        have h6 : (6 : Fin 7).val=6 := rfl
        rw [h6]
        simp only [Fin.val_zero,pow_zero,mul_one,Nat.sub_self]
        exact mul_neg_of_neg_of_pos (coeff 0 6) (pow_pos hp' _)

/-- Given the exact cleared-polynomial identity, strict sign holds on
the entire closed t interval (including t=4). The identity is not assumed proven. -/
theorem retained_negative_from_identity (d t D qstar : ℝ)
    (hd : 7 ≤ d) (ht : 2 ≤ t) (ht4 : t ≤ 4) (hD : 0 < D)
    (identity : D*(qstar+10) =
      clearedHom (d-7) ((4-t)/2) ((t-2)/2)) : qstar + 10 < 0 := by
  have h := clearedHom_negative (d-7) ((4-t)/2) ((t-2)/2)
    (by linarith) (by linarith) (by linarith) (by ring)
  rw [← identity] at h
  by_contra hn
  have hnon := mul_nonneg hD.le (le_of_not_gt hn)
  linarith

end
end OneJump



namespace OneJump
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-- Ascending integer coefficient lists, Horner evaluation. -/
abbrev IP := List ℤ
def ipEval (x : ℝ) : IP → ℝ
  | [] => 0
  | a::as => a+x*ipEval x as

def ipAdd : IP → IP → IP
  | [], ys => ys
  | xs, [] => xs
  | a::as,b::bs => (a+b)::ipAdd as bs

def ipScale (a : ℤ) (xs : IP) : IP := xs.map (a*·)

def ipMul : IP → IP → IP
  | [], _ => []
  | a::as, bs => ipAdd (ipScale a bs) (0::ipMul as bs)

def ipPow (p : IP) : ℕ → IP
  | 0 => [1]
  | n+1 => ipMul p (ipPow p n)

theorem eval_add (x : ℝ) (p q : IP) :
    ipEval x (ipAdd p q) = ipEval x p + ipEval x q := by
  induction p generalizing q with
  | nil => simp [ipAdd,ipEval]
  | cons a as ih =>
    cases q with
    | nil => simp [ipAdd,ipEval]
    | cons b bs => simp [ipAdd,ipEval,ih]; ring

theorem eval_scale (x : ℝ) (a : ℤ) (p : IP) :
    ipEval x (ipScale a p) = a*ipEval x p := by
  induction p with
  | nil => simp [ipScale,ipEval]
  | cons b bs ih =>
    change ipEval x ((a*b)::ipScale a bs) = (a:ℝ)*ipEval x (b::bs)
    simp [ipEval,ih]
    ring

theorem eval_mul (x : ℝ) (p q : IP) :
    ipEval x (ipMul p q) = ipEval x p * ipEval x q := by
  induction p with
  | nil => simp [ipMul,ipEval]
  | cons a as ih =>
    simp [ipMul,eval_add,eval_scale,ipEval,ih]
    ring

theorem eval_pow (x : ℝ) (p : IP) (n : Nat) :
    ipEval x (ipPow p n) = (ipEval x p)^n := by
  induction n with
  | zero => simp [ipPow,ipEval]
  | succ n ih => simp [ipPow,eval_mul,ih,pow_succ]; ring

/-- Data power factor (a*d+l)^e with d=7+w. -/
abbrev Factor := ℤ × ℤ × ℕ

def factorPoly : List Factor → IP
  | [] => [1]
  | (a,l,e)::fs => ipMul (ipPow [7*a+l,a] e) (factorPoly fs)

def evalFactors (d : ℝ) : List Factor → ℝ
  | [] => 1
  | (a,l,e)::fs => (a*d+l)^e * evalFactors d fs

theorem eval_factorPoly (w : ℝ) (fs : List Factor) :
    ipEval w (factorPoly fs) = evalFactors (7+w) fs := by
  induction fs with
  | nil => simp [factorPoly,evalFactors,ipEval]
  | cons x xs ih =>
    rcases x with ⟨a,l,e⟩
    simp [factorPoly,evalFactors,eval_mul,eval_pow,ipEval,ih]
    left
    ring

/-- The paper's positive denominator exponent vector at l=-6,...,3. -/
def denomFactors : List Factor :=
  [(2,-6,1),(2,-5,2),(2,-4,3),(2,-3,4),(2,-2,6),
    (2,-1,8),(2,0,10),(2,1,3),(2,2,2),(2,3,1)]

def denomPoly : IP := factorPoly denomFactors

/-- Signed exponents for Phi_a(k): each tuple contributes one numerator
and denominator linear factor with the same exponent. -/
def phiFactors (a k : ℤ) : List (ℤ × ℤ × ℤ) :=
  if k≥0 then
    (List.range k.toNat).flatMap fun e =>
      [(a+1,k-e,e),(a,k-e,-(e:ℤ))]
  else
    (List.range ((-k).toNat+1)).flatMap fun e =>
      [(a+1,k+e,e),(a,k+e,-(e:ℤ))]

def signedFactors (r j : ℤ) : List (ℤ × ℤ × ℤ) :=
  (denomFactors.map fun (a,l,e) => (a,l,(e:ℤ))) ++
  phiFactors 2 r ++ (phiFactors 1 j).map (fun (a,l,e) => (a,l,-e)) ++
  (phiFactors 1 (r-j)).map (fun (a,l,e) => (a,l,-e))

/-- Consolidate each distinct linear factor in the denominator-cleared term.
Any negative exponent is rejected separately; toNat does not excuse it. -/
def exponents (r j : ℤ) : List (ℤ × ℤ × ℤ) :=
  let fs := signedFactors r j
  ((fs.map fun (a,l,_) => (a,l)).eraseDups).map fun (a,l) =>
    (a,l, ((fs.filter (fun (a',l',_) => a'=a ∧ l'=l)).map fun (_,_,e)=>e).sum)

def retainedPairs : List (ℤ × ℤ) :=
  [-3,-2,-1,0,1].flatMap fun r =>
    ((List.range 6).map fun j : ℕ => (j:ℤ)-1).filterMap fun j =>
      if r ≤ 2*j then some (r,j) else none

def exponentsNonneg : Prop :=
  ∀ rj ∈ retainedPairs, ∀ e ∈ exponents rj.1 rj.2, 0≤e.2.2

-- Finite direct Boolean check, no trusted native decision procedure.
theorem exponents_check :
    retainedPairs.all (fun (r,j) => (exponents r j).all (fun (_,_,e)=>decide (0≤e))) = true := by decide

def clearedTermPoly (r j : ℤ) : IP :=
  factorPoly ((exponents r j).map fun (a,l,e) => (a,l,e.toNat))

def U : IP := [1,1]
def T : IP := [2,4]
def VA : IP := [32,40]
def VB : IP := [50,60]
def VW : IP := [16,16]

def weightPoly (r : ℤ) : IP :=
  if r = -3 then ipPow VA 2
  else if r = -2 then ipScale (-2) (ipMul VA VB)
  else if r = -1 then ipAdd (ipPow VB 2) (ipScale 2 (ipMul VA VW))
  else if r = 0 then ipScale (-2) (ipMul VB VW)
  else ipPow VW 2

def tpower (r j : ℤ) : ℕ := j.toNat+(r-j).toNat

def vPoly (r j : ℤ) : IP :=
  ipScale (if 2*j=r then 1 else 2)
    (ipMul (weightPoly r) (ipMul (ipPow T (tpower r j)) (ipPow U (4-tpower r j))))

/-- Entries are the exact integer coefficients obtained by the manuscript's
factor exponent construction; each outer summand is separable in w,v. -/
def rebuiltCoeff (i j : ℕ) : ℤ :=
  (retainedPairs.map (fun (r,k) =>
    (clearedTermPoly r k).getD i 0 * (vPoly r k).getD j 0)).sum
  + 10*(denomPoly.getD i 0)*((ipPow U 6).getD j 0)

/-- Compare all 287 coefficients directly with original ledger. -/
theorem reconstruction_matches_ledger :
    (List.range 41).all (fun i => (List.range 7).all (fun j =>
      decide (rebuiltCoeff i j = ((largeCoefficients.getD i []).getD j 0)))) = true := by decide

end OneJump



namespace OneJump
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem ipEval_coeffsum (x : ℝ) (p : IP) (n : ℕ) (h : p.length ≤ n) :
    ipEval x p = ∑ i ∈ Finset.range n, (p.getD i 0 : ℝ)*x^i := by
  induction n generalizing p with
  | zero =>
    have h' : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p; simp [ipEval]
  | succ n ih =>
    cases p with
    | nil => simp [ipEval,List.getD]
    | cons a as =>
      rw [Finset.sum_range_succ']
      have h' : as.length ≤ n := by simpa using h
      rw [ipEval,ih as h']
      simp only [List.getD_cons_zero,List.getD_cons_succ,pow_zero,mul_one,pow_succ]
      rw [Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- All retained component polynomials and denominator have the advertised
degrees, checked as finite coefficient-list length bounds. -/
theorem degrees_checked :
    retainedPairs.all (fun (r,j) => decide
      ((clearedTermPoly r j).length≤41 ∧ (vPoly r j).length≤7)) = true := by decide

theorem denom_degrees : denomPoly.length ≤ 41 ∧ (ipPow U 6).length ≤ 7 := by decide

def pairEval (ps : List (ℤ×ℤ)) (w v : ℝ) : ℝ :=
  (ps.map fun (r,j) => ipEval w (clearedTermPoly r j)*ipEval v (vPoly r j)).sum

def pairCoeff (ps : List (ℤ×ℤ)) (i j : ℕ) : ℤ :=
  (ps.map (fun (r,k) => (clearedTermPoly r k).getD i 0 * (vPoly r k).getD j 0)).sum

theorem pairEval_eq (ps : List (ℤ×ℤ)) (w v : ℝ)
    (hlen : ∀ p ∈ ps, (clearedTermPoly p.1 p.2).length ≤ 41 ∧ (vPoly p.1 p.2).length ≤ 7) :
    pairEval ps w v =
    ∑ i ∈ Finset.range 41, ∑ j ∈ Finset.range 7, (pairCoeff ps i j:ℝ)*w^i*v^j := by
  induction ps with
  | nil => simp [pairEval,pairCoeff]
  | cons p ps ih =>
    rcases p with ⟨r,k⟩
    have hp := hlen (r,k) (by simp)
    have hs := ih (fun p h => hlen p (by simp [h]))
    simp only [pairEval,List.map_cons,List.sum_cons]
    change ipEval w (clearedTermPoly r k)*ipEval v (vPoly r k) + pairEval ps w v = _
    rw [ipEval_coeffsum w _ _ hp.1,ipEval_coeffsum v _ _ hp.2,hs,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [pairCoeff,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    ring

/-- Rebuilt polynomial evaluation matches the exact ledger evaluation.
This connects the finite coefficient reconstruction to an actual bivariate
polynomial, not yet to the rational Q* term of the manuscript. -/
theorem reconstructed_eval (w v : ℝ) :
    pairEval retainedPairs w v + 10*ipEval w denomPoly*ipEval v (ipPow U 6) =
      ∑ i ∈ Finset.range 41, ∑ j ∈ Finset.range 7,
        (((largeCoefficients.getD i []).getD j 0 : ℤ):ℝ)*w^i*v^j := by
  have hd : ∀ p ∈ retainedPairs, (clearedTermPoly p.1 p.2).length ≤ 41 ∧ (vPoly p.1 p.2).length ≤ 7 := by
    intro p hp
    have h := List.all_eq_true.mp degrees_checked p hp
    exact of_decide_eq_true h
  rw [pairEval_eq retainedPairs w v hd, ipEval_coeffsum w _ _ denom_degrees.1,
    ipEval_coeffsum v _ _ denom_degrees.2]
  rw [show 10*(∑ i ∈ Finset.range 41, (denomPoly.getD i 0:ℝ)*w^i) =
      ∑ i ∈ Finset.range 41, 10*((denomPoly.getD i 0:ℝ)*w^i) by rw [Finset.mul_sum]]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have all := List.all_eq_true.mp reconstruction_matches_ledger i
    (List.mem_range.mpr (Finset.mem_range.mp hi))
  have eq := of_decide_eq_true (List.all_eq_true.mp all j
    (List.mem_range.mpr (Finset.mem_range.mp hj)))
  rw [← eq]
  simp only [rebuiltCoeff, pairCoeff, Int.cast_add, Int.cast_mul,Int.cast_ofNat]
  ring

end
end OneJump



namespace OneJump
noncomputable section
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

/-- Piecewise actual Phi1 values using the manuscript's exact reindexed
positive and negative product formulas. -/
def phi1 (d : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j then phiPos d j.toNat else phiNeg d (-j).toNat

/-- Retained half-sum summand from formula (1). -/
def centralTerm (d : ℕ) (t : ℝ) (r j : ℤ) : ℝ :=
  (if 2*j=r then 1 else 2) * phi2 d (1-r).toNat *
    t^(tpower r j) / (phi1 d j * phi1 d (r-j))

/-- Retained normalized central row r=1-k; pairs list has exactly
ceil(r/2)≤j≤4 as already encoded in the certificate generator. -/
def retained (d : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  (((retainedPairs.filter fun p => p.1=(1-(k:ℤ))).map
     fun p => centralTerm d t p.1 p.2)).sum

/-- Full normalized central-entry expression using the reflected
half-sum. The equality to factorial transform is still not proved. -/
def centralEntry (d : ℕ) (t : ℝ) (k : ℕ) :=
  retained d t k + omitted d t k

def fullQ (d : ℕ) (t : ℝ) :=
  normalizedQ t (centralEntry d t 4) (centralEntry d t 3)
    (centralEntry d t 2) (centralEntry d t 1) (centralEntry d t 0)

def retainedQ (d : ℕ) (t : ℝ) :=
  normalizedQ t (retained d t 4) (retained d t 3)
    (retained d t 2) (retained d t 1) (retained d t 0)

theorem exact_tail_difference (d : ℕ) (t : ℝ) :
    fullQ d t-retainedQ d t =
      normalizedQ t (omitted d t 4) (omitted d t 3) (omitted d t 2)
      (omitted d t 1) (omitted d t 0) := by
  unfold fullQ retainedQ centralEntry normalizedQ
  ring

theorem fullQ_tail (d : ℕ) (t : ℝ) (hd : 7≤d) (ht : 2≤t) (ht4 : t≤4) :
    fullQ d t-retainedQ d t < 10 := by
  rw [exact_tail_difference]
  exact normalized_actual_tail_bound d t hd ht ht4


theorem evalFactors_positive (d : ℝ) (fs : List Factor)
    (h : ∀ f ∈ fs, 0 < (f.1:ℝ)*d+f.2.1) : 0 < evalFactors d fs := by
  induction fs with
  | nil => simp [evalFactors]
  | cons f fs ih =>
    rcases f with ⟨a,l,e⟩
    rw [evalFactors]
    exact mul_pos (pow_pos (h (a,l,e) (by simp)) _) (ih (fun f hf => h f (by simp [hf])))

/-- The denominator used in the coefficient certificate is positive. -/
theorem cleared_denominator_positive (d : ℝ) (hd : 7≤d) :
    0 < evalFactors d denomFactors := by
  apply evalFactors_positive
  intro f hf
  have hh : denomFactors.all (fun (a,l,_) => decide (a=2 ∧ -6≤l)) = true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp hh f hf)
  rcases f with ⟨a,l,e⟩
  change a=2 ∧ -6≤l at h
  obtain ⟨rfl,hl⟩ := h
  have hr : (-6:ℝ)≤l := by exact_mod_cast hl
  change 0<(2:ℝ)*d+l
  linarith

/-- The entire large-d scalar negativity conclusion, conditional only
on the exact rational-to-homogeneous-polynomial identity. No residual
numerical bound assumptions remain. This still does not identify the
central Entry formula with the factorial-defined Hoggatt transform. -/
theorem large_d_scalar_negative (d : ℕ) (t : ℝ)
    (hd : 7≤d) (ht : 2≤t) (ht4 : t≤4)
    (certificate_identity :
      evalFactors d denomFactors * (retainedQ d t+10) =
        clearedHom ((d:ℝ)-7) ((4-t)/2) ((t-2)/2)) :
    fullQ d t < 0 := by
  have hdR : (7:ℝ)≤d := by exact_mod_cast hd
  have h := retained_negative_from_identity d t (evalFactors d denomFactors)
    (retainedQ d t) hdR ht ht4 (cleared_denominator_positive d hdR) certificate_identity
  linarith [fullQ_tail d t hd ht ht4]

/-- Verified evaluation of the independently reconstructed polynomial
is strictly negative at every w,v≥0. -/
theorem rebuilt_eval_negative (w v : ℝ) (hw : 0≤w) (hv : 0≤v) :
    pairEval retainedPairs w v + 10*ipEval w denomPoly*ipEval v (ipPow U 6) < 0 := by
  rw [reconstructed_eval]
  have coeff : ∀ i∈Finset.range 41, ∀ j∈Finset.range 7,
    (((largeCoefficients.getD i []).getD j 0:ℤ):ℝ) < 0 := by
    intro i hi j hj
    have h := lc_neg ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩
    exact_mod_cast h
  have term_nonpos : ∀ i∈Finset.range 41, ∀ j∈Finset.range 7,
    (((largeCoefficients.getD i []).getD j 0:ℤ):ℝ)*w^i*v^j ≤ 0 := by
    intro i hi j hj
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (coeff i hi j hj).le (pow_nonneg hw _))
      (pow_nonneg hv _)
  apply Finset.sum_neg'
  · intro i hi; exact Finset.sum_nonpos (fun j hj=>term_nonpos i hi j hj)
  · refine ⟨0,by simp,?_⟩
    apply Finset.sum_neg'
    · intro j hj; exact term_nonpos 0 (by simp) j hj
    · refine ⟨0,by simp,?_⟩
      simpa only [pow_zero,mul_one] using coeff 0 (by simp) 0 (by simp)

end
end OneJump


#print axioms OneJump.dim_one_to_six
#print axioms OneJump.determinant_negative_of_qform
#print axioms OneJump.phiPos_lower
#print axioms OneJump.phiNeg_lower
#print axioms OneJump.term_majorant
#print axioms OneJump.L_tail
#print axioms OneJump.omitted_nonneg
#print axioms OneJump.omitted_minus3
#print axioms OneJump.omitted_minus1
#print axioms OneJump.omitted_plus1
#print axioms OneJump.normalized_actual_tail_bound
#print axioms OneJump.lc_neg
#print axioms OneJump.clearedHom_negative
#print axioms OneJump.exponents_check
#print axioms OneJump.reconstruction_matches_ledger
#print axioms OneJump.reconstructed_eval
#print axioms OneJump.fullQ_tail
#print axioms OneJump.cleared_denominator_positive
#print axioms OneJump.large_d_scalar_negative
#print axioms OneJump.rebuilt_eval_negative
