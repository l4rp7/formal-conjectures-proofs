/-
Copyright 2026 The Formal Conjectures Authors.


Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at


    https://www.apache.org/licenses/LICENSE-2.0


Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module


public import FormalConjecturesUtil


/-!
# Conjectures associated with A113255


Corresponds to m = 9 in a family of 4th-order linear recurrence sequences


This sequence is defined by the recurrence relation
$a(n) = -4 a(n-1) + 324 a(n-3) + 6561 a(n-4)$ for n > 3.
Initial values are $a(0) = -1, a(1) = 4, a(2) = 227, a(3) = 5329$.


*References:*
- [A113255](https://oeis.org/A113255)
-/


@[expose] public section


namespace OeisA113255


/--
a n is the sequence defined by the linear recurrence
$a(n) = -4 a(n-1) + 324 a(n-3) + 6561 a(n-4)$ with initial values $-1, 4, 227, 5329$.
-/
def a : ℕ → ℤ
| 0 => -1
| 1 => 4
| 2 => 227
| 3 => 5329
| n + 4 => -4 * a (n + 3) + 324 * a (n + 1) + 6561 * a n


@[category test, AMS 11]
theorem a_0 : a 0 = -1 := by rfl


@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by rfl


@[category test, AMS 11]
theorem a_2 : a 2 = 227 := by rfl


@[category test, AMS 11]
theorem a_3 : a 3 = 5329 := by rfl


@[category test, AMS 11]
theorem a_4 : a 4 = -26581 := by rfl


private def b : ℕ → ℤ
  | 0 => 2
  | 1 => 73
  | n + 2 => -4 * b (n + 1) - 81 * b n


private lemma a_even_odd_formula (n : ℕ) :
    (6237 * a (2 * n) = b (n + 1) ^ 2 - 73 * b n * b (n + 1) - 227 * b n ^ 2 ∧
     a (2 * n + 1) = b n ^ 2) ∧
    (6237 * a (2 * (n + 1)) = b (n + 2) ^ 2 - 73 * b (n + 1) * b (n + 2) - 227 * b (n + 1) ^ 2 ∧
     a (2 * (n + 1) + 1) = b (n + 1) ^ 2) := by
  induction n with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [a, b]
  | succ n ih =>
    rcases ih with ⟨⟨h2n, h2n1⟩, ⟨h2n2, h2n3⟩⟩
    refine ⟨⟨h2n2, h2n3⟩, ?_⟩
    have hb2 : b (n + 2) = -4 * b (n + 1) - 81 * b n := rfl
    have hb3 : b (n + 3) = -4 * b (n + 2) - 81 * b (n + 1) := rfl
    have ha4 : a (2 * (n + 2)) =
        -4 * a (2 * (n + 1) + 1) + 324 * a (2 * n + 1) + 6561 * a (2 * n) := by
      have h : 2 * (n + 2) = 2 * n + 4 := by omega
      rw [h, a]
      have h3 : 2 * n + 3 = 2 * (n + 1) + 1 := by omega
      rw [h3]
    have ha5 : a (2 * (n + 2) + 1) =
        -4 * a (2 * (n + 2)) + 324 * a (2 * (n + 1)) + 6561 * a (2 * n + 1) := by
      have h : 2 * (n + 2) + 1 = (2 * n + 1) + 4 := by omega
      rw [h, a]
      have h4' : 2 * n + 1 + 3 = 2 * (n + 2) := by omega
      have h2' : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [h4', h2']
    have h4 : 6237 * a (2 * (n + 2)) =
        b (n + 3) ^ 2 - 73 * b (n + 2) * b (n + 3) - 227 * b (n + 2) ^ 2 := by
      calc 6237 * a (2 * (n + 2))
          = 6237 * (-4 * a (2 * (n + 1) + 1) + 324 * a (2 * n + 1) + 6561 * a (2 * n)) := by rw [ha4]
        _ = -4 * 6237 * a (2 * (n + 1) + 1) + 324 * 6237 * a (2 * n + 1) +
            6561 * (6237 * a (2 * n)) := by ring
        _ = -4 * 6237 * b (n + 1) ^ 2 + 324 * 6237 * b n ^ 2 +
            6561 * (b (n + 1) ^ 2 - 73 * b n * b (n + 1) - 227 * b n ^ 2) := by rw [h2n3, h2n1, h2n]
        _ = b (n + 3) ^ 2 - 73 * b (n + 2) * b (n + 3) - 227 * b (n + 2) ^ 2 := by
            rw [hb3, hb2]; ring
    refine ⟨h4, ?_⟩
    have h5_mul : 6237 * a (2 * (n + 2) + 1) = 6237 * b (n + 2) ^ 2 := by
      calc 6237 * a (2 * (n + 2) + 1)
          = 6237 * (-4 * a (2 * (n + 2)) + 324 * a (2 * (n + 1)) + 6561 * a (2 * n + 1)) := by rw [ha5]
        _ = -4 * (6237 * a (2 * (n + 2))) + 324 * (6237 * a (2 * (n + 1))) +
            6561 * 6237 * a (2 * n + 1) := by ring
        _ = -4 * (b (n + 3) ^ 2 - 73 * b (n + 2) * b (n + 3) - 227 * b (n + 2) ^ 2) +
            324 * (b (n + 2) ^ 2 - 73 * b (n + 1) * b (n + 2) - 227 * b (n + 1) ^ 2) +
            6561 * 6237 * b n ^ 2 := by rw [h4, h2n2, h2n1]
        _ = 6237 * b (n + 2) ^ 2 := by rw [hb3, hb2]; ring
    exact mul_left_cancel₀ (by norm_num : (6237 : ℤ) ≠ 0) h5_mul


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: $a(m, 2n+1)$ is a perfect square for all $m, n$ (see A113249).
Specialized for $m=9$, which is A113255.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a113249-family-square-terms-lean/blob/9b999db08344184285e8050c2722c845fd5f5309/lean/OeisA113249FamilyFC.lean#L126-L134"]
theorem conjecture : ∀ n : ℕ, IsSquare (a (2 * n + 1)) := by
  intro n
  exact ⟨b n, by rw [(a_even_odd_formula n).1.2, sq]⟩


end OeisA113255