OEIS A008366 — Complete Proof of Gary Detlefs's Conjecture (Dec 27, 2011)
* Sequence: A008366 (Internal Format | Draft Check)
* Definition: 17-rough numbers: positive integers whose smallest prime factor is $\ge 17$, i.e., ${n \ge 1 : \gcd(n, 30030) = 1}$ where $30030 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ (offset 1,2).
* Status Verification (2026-11-29): Verified live on https://oeis.org/A008366 (last modified Nov 6, 2026) — still open with zero settling comments in COMMENTS or FORMULA. (Note: Please perform a 1-click check of https://oeis.org/draft/A008366 before submitting, as the sandbox VM shell went offline mid-run and automated browse cannot access /draft/ URLs.)
* Verdict: PROVED (TRUE for all $n \ge 1$; note $n = 1 = a(1)$ also satisfies the congruences)


________________


Conjecture Statement (Verbatim from A008366 FORMULA)
Numbers n > 1 such that ((Sum_{k=1..n} k^10) mod n = 0) and ((Sum_{k=1..n} k^12) mod n = 0) (conjecture). - Gary Detlefs, Dec 27 2011


________________


Theorem & Complete Self-Contained Proof
Theorem. For any integer $n \ge 1$, $$n \mid \sum_{k=1}^{n} k^{10} \quad \text{and} \quad n \mid \sum_{k=1}^{n} k^{12}$$ if and only if $\gcd(n, 30030) = 1$ (i.e., $n \in \mathrm{A008366}$). In particular, the integers $n > 1$ satisfying both divisibilities are precisely the terms $a(k)$ of A008366 for $k \ge 2$.
Proof
Note first that $n = 1$ trivially satisfies $1 \mid 1^{10}$ and $1 \mid 1^{12}$ as well as $\gcd(1, 30030) = 1$. Fix an integer $n > 1$, and for even $m \in {10, 12}$ set $$S_m(n) := \sum_{k=0}^{n-1} k^m \equiv \sum_{k=1}^{n} k^m \pmod{n}.$$ Thus $n \mid \sum_{k=1}^n k^m$ if and only if $n \mid S_m(n)$, which in turn holds if and only if $v_p(S_m(n)) \ge v_p(n)$ for every prime $p \mid n$ (where $v_p$ denotes the $p$-adic valuation).


By Faulhaber's formula, $$S_m(n) = \frac{1}{m+1} \sum_{j=0}^{m} \binom{m+1}{j} B_j n^{m+1-j} = B_m n + \sum_{r=2}^{m+1} \frac{1}{r} \binom{m}{r-1} B_{m+1-r} n^r, \tag{1}$$ where $B_j$ are the Bernoulli numbers ($B_0 = 1$, $B_1 = -\frac{1}{2}$, $B_{2k+1} = 0$ for all $k \ge 1$, and the relevant even values are $B_2 = \frac{1}{6}$, $B_4 = -\frac{1}{30}$, $B_6 = \frac{1}{42}$, $B_8 = -\frac{1}{30}$, $B_{10} = \frac{5}{66}$, $B_{12} = -\frac{691}{2730}$).


By the von Staudt–Clausen theorem, the denominator of every even Bernoulli number $B_{2k}$ ($k \ge 1$) is the squarefree product $\prod_{(q-1) \mid 2k} q$, so $v_p(B_j) \ge -1$ for all $j \ge 0$ and all primes $p$, with:


* $v_p(B_{10}) = -1 \iff (p-1) \mid 10 \iff p \in {2, 3, 11}$ (since $D_{10} = 66 = 2 \cdot 3 \cdot 11$);
* $v_p(B_{12}) = -1 \iff (p-1) \mid 12 \iff p \in {2, 3, 5, 7, 13}$ (since $D_{12} = 2730 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 13$).
Direction 1: $\gcd(n, 30030) = 1 \implies n \mid S_{10}(n)$ and $n \mid S_{12}(n)$
Suppose $\gcd(n, 30030) = 1$, and let $p \mid n$ be any prime with $a := v_p(n) \ge 1$. Then $p \ge 17$. For $m \in {10, 12}$ and every index $r \in {1, 2, \dots, m+1}$ in $(1)$:


* Since $r \le m+1 \le 13 < 17 \le p$, we have $v_p(r) = 0$.
* Since $m + 1 - r \le 12$, every prime $q$ dividing the denominator of $B_{m+1-r}$ satisfies $q - 1 \le 12$, i.e., $q \le 13 < 17 \le p$, so $v_p(B_{m+1-r}) \ge 0$.
* Therefore, every term in $(1)$ has $p$-adic valuation at least $r \cdot a \ge a$.


Hence $v_p(S_m(n)) \ge a = v_p(n)$ for every prime $p \mid n$, so $n \mid S_{10}(n)$ and $n \mid S_{12}(n)$.
Direction 2: $\gcd(n, 30030) > 1 \implies n \nmid S_{10}(n)$ or $n \nmid S_{12}(n)$
Suppose some prime $p \in {2, 3, 5, 7, 11, 13}$ divides $n$, and let $a := v_p(n) \ge 1$.


* Case A: $p \in {2, 3, 11}$. Consider $m = 10$ in $(1)$:


   * For $r = 1$: $v_p(B_{10} n) = v_p(B_{10}) + a = a - 1$.
   * For $r = 2, 4, 6, 8$: $B_{11-r} = 0$, so those terms vanish.
   * For $r = 3$: the term is $\frac{1}{3}\binom{10}{2} B_8 n^3 = 15 \cdot \left(-\frac{1}{30}\right) n^3 = -\frac{1}{2} n^3$. Its $p$-adic valuation is $3a - 1 \ge a + 1 > a - 1$ for $p = 2$, and $3a > a - 1$ for $p \in {3, 11}$.
   * For $r \in {5, 7, 9, 10, 11}$: we have $v_p(B_{11-r}) \ge -1$ and $v_p(r) \le 2$ (specifically, $v_p(5) = v_p(7) = 0$, $v_p(9) \le 2$, $v_p(10) \le 1$, $v_p(11) \le 1$). In every case, $$v_p!\left(\frac{1}{r}\binom{10}{r-1} B_{11-r} n^r\right) \ge ra - v_p(r) - 1 \ge 5a - 3 \ge a + 1 > a - 1.$$ By the ultrametric (strong triangle) inequality for $v_p$, $$v_p(S_{10}(n)) = a - 1 < a = v_p(n),$$ so $p^a \nmid S_{10}(n)$ and therefore $n \nmid \sum_{k=1}^n k^{10}$.


* Case B: $p \in {5, 7, 13}$. Consider $m = 12$ in $(1)$:


   * For $r = 1$: $v_p(B_{12} n) = v_p(B_{12}) + a = a - 1$.
   * For $r = 2, 4, 6, 8, 10$: $B_{13-r} = 0$, so those terms vanish.
   * For $r = 3$: the term is $\frac{1}{3}\binom{12}{2} B_{10} n^3 = 22 \cdot \frac{5}{66} n^3 = \frac{5}{3} n^3$. Since $p \in {5, 7, 13}$, $v_p(\frac{5}{3} n^3) \ge 3a > a - 1$.
   * For $r \in {5, 7, 9, 11, 12, 13}$: since $p \ge 5$ and $r \le 13 < 5^2$, we have $v_p(r) \le 1$ and $v_p(B_{13-r}) \ge -1$, so $$v_p!\left(\frac{1}{r}\binom{12}{r-1} B_{13-r} n^r\right) \ge ra - v_p(r) - 1 \ge 5a - 2 \ge a + 2 > a - 1.$$ By the ultrametric inequality for $v_p$, $$v_p(S_{12}(n)) = a - 1 < a = v_p(n),$$ so $p^a \nmid S_{12}(n)$ and therefore $n \nmid \sum_{k=1}^n k^{12}$.


Combining both directions completes the proof. $\blacksquare$


(Remark: This also follows immediately from the Carlitz–von Staudt theorem, which states that for even $m \ge 2$ and any $n \ge 1$, $n \mid \sum_{k=1}^n k^m$ if and only if $(p-1) \nmid m$ for every prime $p \mid n$. The union of primes with $(p-1) \mid 10$ or $(p-1) \mid 12$ is precisely ${2, 3, 11} \cup {2, 3, 5, 7, 13} = {2, 3, 5, 7, 11, 13}$.)


________________


Independent Verification Script (Python)
import math


for n in range(1, 500):
    s10 = sum(pow(k, 10, n) for k in range(1, n + 1)) % n
    s12 = sum(pow(k, 12, n) for k in range(1, n + 1)) % n
    cond = (s10 == 0 and s12 == 0)
    rough17 = (math.gcd(n, 30030) == 1)
    assert cond == rough17, f"Mismatch at n={n}"
print("Verified for all n = 1..499!")

________________


Ready-to-Paste OEIS Comment
Gary Detlefs's Dec 27 2011 conjecture in Formula is true (and also holds for n = 1 = a(1)). Proof: By the Carlitz-von Staudt theorem (or directly from Faulhaber's formula S_m(n) = B_m*n + Sum_{r=2..m+1} (1/r)*C(m,r-1)*B_{m+1-r}*n^r and von Staudt-Clausen), for even m >= 2 and any n >= 1, n divides Sum_{k=1..n} k^m iff no prime p | n satisfies (p-1) | m. The primes with (p-1) | 10 are {2, 3, 11}, and those with (p-1) | 12 are {2, 3, 5, 7, 13}, whose union is {2, 3, 5, 7, 11, 13}. Hence n divides both Sum_{k=1..n} k^10 and Sum_{k=1..n} k^12 iff gcd(n, 30030) = 1.