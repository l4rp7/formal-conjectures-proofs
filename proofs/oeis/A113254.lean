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
# Square odd-indexed terms in the recurrence $a(n) = 8a(n-1) - 8a(n-2) + 8a(n-3) - a(n-4)$


A113254: Corresponds to $m = 8$ in a family of 4th-order linear recurrence sequences.


The sequence $a(n)$ is defined by the initial conditions $a(0)=-1, a(1)=4, a(2)=176, a(3)=3136$,
and the linear recurrence relation
$a(n) = -4 * a (n-1) + 256 * a (n-3) + 4096 * a (n-4)$ for $n \ge 4$.


*References:*
- [A113254](https://oeis.org/A113254)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/


@[expose] public section


namespace OeisA113254




open Nat Int


/--
The sequence $a(n)$ is defined by the initial conditions $a(0)=-1, a(1)=4, a(2)=176, a(3)=3136$,
and the linear recurrence relation
$a(n) = -4 * a (n-1) + 256 * a (n-3) + 4096 * a (n-4)$ for $n \ge 4$.
-/
def a (n : ℕ) : ℤ :=
  match n with
  | 0 => -1
  | 1 => 4
  | 2 => 176
  | 3 => 3136
  | n' + 4 => -4 * a (n' + 3) + 256 * a (n' + 1) + 4096 * a n'




@[category test, AMS 11]
lemma a_0 : a 0 = -1 := by rfl


@[category test, AMS 11]
lemma a_1 : a 1 = 4 := by rfl


@[category test, AMS 11]
lemma a_2 : a 2 = 176 := by rfl


@[category test, AMS 11]
lemma a_3 : a 3 = 3136 := by rfl


@[category test, AMS 11]
lemma a_4 : a 4 = -15616 := by rfl


private def b : ℕ → ℤ
  | 0 => 2
  | 1 => 56
  | n + 2 => -4 * b (n + 1) - 64 * b n


private lemma a_even_odd_formula (n : ℕ) :
    (3840 * a (2 * n) = b (n + 1) ^ 2 - 56 * b n * b (n + 1) - 176 * b n ^ 2 ∧
     a (2 * n + 1) = b n ^ 2) ∧
    (3840 * a (2 * (n + 1)) = b (n + 2) ^ 2 - 56 * b (n + 1) * b (n + 2) - 176 * b (n + 1) ^ 2 ∧
     a (2 * (n + 1) + 1) = b (n + 1) ^ 2) := by
  induction n with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [a, b]
  | succ n ih =>
    rcases ih with ⟨⟨h2n, h2n1⟩, ⟨h2n2, h2n3⟩⟩
    refine ⟨⟨h2n2, h2n3⟩, ?_⟩
    have hb2 : b (n + 2) = -4 * b (n + 1) - 64 * b n := rfl
    have hb3 : b (n + 3) = -4 * b (n + 2) - 64 * b (n + 1) := rfl
    have ha4 : a (2 * (n + 2)) =
        -4 * a (2 * (n + 1) + 1) + 256 * a (2 * n + 1) + 4096 * a (2 * n) := by
      have h : 2 * (n + 2) = 2 * n + 4 := by omega
      rw [h, a]
      have h3 : 2 * n + 3 = 2 * (n + 1) + 1 := by omega
      rw [h3]
    have ha5 : a (2 * (n + 2) + 1) =
        -4 * a (2 * (n + 2)) + 256 * a (2 * (n + 1)) + 4096 * a (2 * n + 1) := by
      have h : 2 * (n + 2) + 1 = (2 * n + 1) + 4 := by omega
      rw [h, a]
      have h4' : 2 * n + 1 + 3 = 2 * (n + 2) := by omega
      have h2' : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [h4', h2']
    have h4 : 3840 * a (2 * (n + 2)) =
        b (n + 3) ^ 2 - 56 * b (n + 2) * b (n + 3) - 176 * b (n + 2) ^ 2 := by
      calc 3840 * a (2 * (n + 2))
          = 3840 * (-4 * a (2 * (n + 1) + 1) + 256 * a (2 * n + 1) + 4096 * a (2 * n)) := by rw [ha4]
        _ = -4 * 3840 * a (2 * (n + 1) + 1) + 256 * 3840 * a (2 * n + 1) +
            4096 * (3840 * a (2 * n)) := by ring
        _ = -4 * 3840 * b (n + 1) ^ 2 + 256 * 3840 * b n ^ 2 +
            4096 * (b (n + 1) ^ 2 - 56 * b n * b (n + 1) - 176 * b n ^ 2) := by rw [h2n3, h2n1, h2n]
        _ = b (n + 3) ^ 2 - 56 * b (n + 2) * b (n + 3) - 176 * b (n + 2) ^ 2 := by
            rw [hb3, hb2]; ring
    refine ⟨h4, ?_⟩
    have h5_mul : 3840 * a (2 * (n + 2) + 1) = 3840 * b (n + 2) ^ 2 := by
      calc 3840 * a (2 * (n + 2) + 1)
          = 3840 * (-4 * a (2 * (n + 2)) + 256 * a (2 * (n + 1)) + 4096 * a (2 * n + 1)) := by rw [ha5]
        _ = -4 * (3840 * a (2 * (n + 2))) + 256 * (3840 * a (2 * (n + 1))) +
            4096 * 3840 * a (2 * n + 1) := by ring
        _ = -4 * (b (n + 3) ^ 2 - 56 * b (n + 2) * b (n + 3) - 176 * b (n + 2) ^ 2) +
            256 * (b (n + 2) ^ 2 - 56 * b (n + 1) * b (n + 2) - 176 * b (n + 1) ^ 2) +
            4096 * 3840 * b n ^ 2 := by rw [h4, h2n2, h2n1]
        _ = 3840 * b (n + 2) ^ 2 := by rw [hb3, hb2]; ring
    exact mul_left_cancel₀ (by norm_num : (3840 : ℤ) ≠ 0) h5_mul


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: $a(8, 2n+1)$ is a perfect square for all $n$ (see A113249).


A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/113254.wip.lean#L130"]
theorem a_odd_is_square : ∀ n : ℕ, IsSquare (a (2 * n + 1)) := by
  intro n
  exact ⟨b n, by rw [(a_even_odd_formula n).1.2, sq]⟩


end OeisA113254