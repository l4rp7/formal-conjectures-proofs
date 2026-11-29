OEIS A080674 — Complete Proof of Alexandre Wajnberg's Conjecture (Apr 25, 2005)
* Sequence: A080674 (Internal Format | Draft Check)
* Definition: $a(n) = \frac{4}{3}(4^n - 1)$ (offset 0,2: $0, 4, 20, 84, 340, 1364, \dots$).
* Status Verification (2026-11-29): Verified live on https://oeis.org/A080674 (last modified Sep 27, 2026) — still open with zero settling comments in COMMENTS. (Note: Please perform a 1-click check of https://oeis.org/draft/A080674 before submitting, as the sandbox VM shell went offline mid-run and automated browse cannot access /draft/ URLs.)
* Verdict: PROVED (TRUE for all $n \ge 0$)


________________


Conjecture Statement (Verbatim from A080674 COMMENTS)
Conjectured to be the number of integers from 0 to (10^n)-1 that lack 0, 1, 2, 3, 4 and 5 as a digit. - Alexandre Wajnberg, Apr 25 2005


________________


Theorem & Complete Rigorous Proof
Theorem. For every integer $n \ge 0$, the number of integers $k \in {0, 1, \dots, 10^n - 1}$ whose standard base-10 representation lacks the digits $0, 1, 2, 3, 4, 5$ is equal to $$a(n) = \frac{4}{3}(4^n - 1).$$
Proof
* Base case ($n = 0$): The interval ${0, 1, \dots, 10^0 - 1} = {0}$ consists solely of the integer $0$, whose base-10 representation contains the forbidden digit $0$. Hence the count is $0 = \frac{4}{3}(4^0 - 1) = a(0)$.


* General case ($n \ge 1$): An integer $k \in {0, 1, \dots, 10^n - 1}$ lacks digits $0, 1, 2, 3, 4, 5$ if and only if every digit in its standard base-10 representation belongs to the 4-element set ${6, 7, 8, 9}$.


   1. Since $0$ contains the digit $0$, any valid $k$ satisfies $1 \le k \le 10^n - 1$, so its base-10 representation has length $L \in {1, 2, \dots, n}$.
   2. Since $0 \notin {6, 7, 8, 9}$, there is no leading-zero restriction: every string of length $L$ over ${6, 7, 8, 9}$ corresponds bijectively to a unique valid integer $k$ with $10^{L-1} \le k < 10^L$.
   3. Thus there are exactly $4^L$ valid integers of length $L$.


Summing over all lengths $L = 1, 2, \dots, n$ yields the finite geometric series $$\sum_{L=1}^{n} 4^L = 4 \cdot \frac{4^n - 1}{4 - 1} = \frac{4}{3}(4^n - 1) = a(n). \quad \blacksquare$$


________________


Independent Verification Script (Python)
def a(n):
    return 4 * (4**n - 1) // 3


for n in range(0, 7):
    count = sum(1 for k in range(10**n) if set(str(k)).issubset({'6', '7', '8', '9'}))
    assert count == a(n), f"Mismatch at n={n}: {count} != {a(n)}"
    print(f"n={n}: count={count} == a(n)={a(n)}")

________________


Ready-to-Paste OEIS Comment
Alexandre Wajnberg's Apr 25 2005 conjecture is true for all n >= 0. Proof: For n = 0, {0} has 0 = a(0) valid integers. For n >= 1, an integer in [0, 10^n - 1] lacks digits 0..5 iff its base-10 representation has length L in {1, ..., n} with all digits in {6, 7, 8, 9} (no leading-zero restriction since 0 is excluded), giving Sum_{L=1..n} 4^L = (4/3)*(4^n - 1) = a(n).