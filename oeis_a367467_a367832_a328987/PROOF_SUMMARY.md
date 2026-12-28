# Proof Summary: OEIS A367467, OEIS A367832, and OEIS A328987

- **Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
- **Formalization:** `oeis_a367467_a367832_a328987.lean` (Pure Lean 4 Core `v4.33.1`, zero external imports, zero warnings, zero `sorry`)
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only

## Results Proved Unconditionally

1. **Exact Closed Form of OEIS A328987 (`a328987_closed_form`, `A'_B'_C'_is_A328987Triple`)**:
   Let $s(n) = \lfloor \sqrt{2n(n+1)} \rfloor = \lfloor (2n+1)/\sqrt{2} \rfloor$ (OEIS A001953). The unique mex-defined triple $(A, B, C)$ of OEIS A328987 ($A(0)=1, B(0)=2, C(0)=3$; $A(n) = \operatorname{mex}$, $B(n) = \operatorname{mex}$, $C(n) = n + A(n) + B(n)$) satisfies for all $n \ge 0$:
   $$A(n) = n + 1 + s(n), \qquad B(n) = n + 2 + s(n), \qquad C(n) = 3n + 3 + 2s(n).$$
   *Proof sketch:* Using pure-integer `Nat.sqrt` bounds and the irrationality of $\sqrt{2}$, we establish that $A'$, $B'$, $C'$ are pairwise disjoint and partition $\mathbb{Z}_{\ge 1}$ via the exact complementary counting function $\operatorname{countCompAB}(N) = 3N - 1 - s(N) - s(N-1)$, which increments by 1 precisely outside $A' \cup B'$ and satisfies $\operatorname{countCompAB}(C'(n)) = n + 1$.

2. **Thomas Scheuerle's Nov 26, 2023 Conjectures on OEIS A367467 & OEIS A367832 (`g_is_A367467`, `scheuerle_a367467_a367832_conjectures`)**:
   Let $U(m) = \operatorname{A083051}(m) = 2m + 1 + \lfloor m\sqrt{2} \rfloor$, $W(k) = 1 + \lfloor k\sqrt{2} \rfloor$, $X_{184}(m) = \operatorname{A184119}(m+1) = 2m + 2 + s(m)$, and $S_3(j) = j + 1 + \lfloor j\sqrt{2} \rfloor$. We prove the exact three-way partition $\mathbb{Z}_{\ge 1} = U \sqcup X_{184} \sqcup S_3$ with $W = X_{184} \sqcup S_3$. The piecewise sequence
   $$g(n) = \begin{cases} X_{184}(m) - U(m) \in \{1, 2\} & \text{if } n = U(m), \\ \lfloor n/\sqrt{2} \rfloor & \text{if } n \notin U \end{cases}$$
   maps $n \mapsto n + g(n)$ bijectively onto $W$ (sending $U(m) \mapsto X_{184}(m)$ and $W(k) \mapsto S_3(k)$) and achieves $g(W(k)) = k$, which forces $g$ to be the unique lexicographically earliest sequence of OEIS A367467. Consequently, for all $n \ge 1$, the dispersion array OEIS A367832 satisfies:
   $$T(n, 2) = \operatorname{A184119}(n), \qquad T(n, 3) = \operatorname{A328987}(n - 1) = \lfloor \operatorname{A184119}(n)(1 + 1/\sqrt{2}) \rfloor.$$

3. **Disproof of Colin Barker's (Nov 8, 2019) Recurrence Conjecture on OEIS A328987 (`barker_a328987_recurrence_disproved`)**:
   Exact counterexample at $n = 61$: $C(61) = 358 \ne 360 = C(60) + C(49) - C(48)$.

4. **Disproof of Stefano Spezia's (Nov 2, 2021) Asymptotic Conjecture on OEIS A328987 (`spezia_a328987_asymptotic_disproved`)**:
   For every $n \ge 1001$, $1000\,C(n) < 5833\,n$ and $6\,C(n) < 35\,n$, giving a uniform gap $35/6 - C(n)/n > 1/3000$ and ruling out $C(n) \sim 35n/6$ (the true asymptotic is $(3 + 2\sqrt{2})n \approx 5.82843n$).
