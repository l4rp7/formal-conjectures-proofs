OEIS A000918 — Settlement of Alexandre Wajnberg's Conjecture (Apr 25, 2005)
* Sequence: A000918 (Internal Format | Draft Check)
* Definition: $a(n) = 2^n - 2$ (offset 0,3: $a(0) = -1, a(1) = 0, a(2) = 2, a(3) = 6, a(4) = 14, \dots$).
* Status Verification (2026-11-29): Verified live on https://oeis.org/A000918/internal (last modified Nov 7, 2026) — still open with zero settling comments for Wajnberg's Apr 25, 2005 conjecture. (Note: Please perform a 1-click check of https://oeis.org/draft/A000918 before submitting, as the sandbox VM shell went offline mid-run and automated browse cannot access /draft/ URLs.)
* Verdict: DISPROVED AS INDEXED (off by 1 for every $n \ge 1$) AND PROVED FOR $a(n+1)$


________________


Conjecture Statement (Verbatim from A000918 %C)
For n >= 1, conjectured to be the number of integers from 0 to (10^n)-1 that lack 0, 1, 2, 3, 4, 5, 6 and 7 as a digit. - _Alexandre Wajnberg_, Apr 25 2005


________________


Exact Count, Counterexample, and Rigorous Proof
Let $N(n)$ denote the number of integers $k \in {0, 1, \dots, 10^n - 1}$ whose standard base-10 representation contains none of the digits $0, 1, 2, 3, 4, 5, 6, 7$.


Theorem. For every integer $n \ge 1$, $$N(n) = 2^{n+1} - 2 = a(n+1).$$ In particular, as stated for $a(n) = 2^n - 2$, Wajnberg's conjecture is false for every $n \ge 1$ (off by one index): the smallest counterexample is $n = 1$, where the qualifying integers in ${0, 1, \dots, 9}$ are ${8, 9}$, giving $N(1) = 2 \ne a(1) = 0$.
Proof
Let $n \ge 1$. An integer $k \in {0, 1, \dots, 10^n - 1}$ lacks digits $0, 1, 2, 3, 4, 5, 6, 7$ if and only if every digit in its standard base-10 representation belongs to the 2-element set ${8, 9}$.


* Since $0$ contains the digit $0$, we have $k \ge 1$.
* Because $1 \le k \le 10^n - 1$, the base-10 representation of $k$ has length $L \in {1, 2, \dots, n}$.
* Because $0 \notin {8, 9}$, there is no leading-zero restriction: every length-$L$ string over ${8, 9}$ corresponds bijectively to a unique valid integer $k$ with $10^{L-1} \le k < 10^L$.
* Hence there are exactly $2^L$ qualifying integers of length $L$.


Summing over all lengths $L = 1, 2, \dots, n$: $$N(n) = \sum_{L=1}^{n} 2^L = 2(2^n - 1) = 2^{n+1} - 2 = a(n+1).$$
Explicit Verification of Small Terms
$n$
	Range $[0, 10^n - 1]$
	Qualifying integers (digits in ${8, 9}$)
	Exact count $N(n)$
	$a(n) = 2^n - 2$
	$a(n+1) = 2^{n+1} - 2$
	$1$
	$[0, 9]$
	$8, 9$
	$2$
	$0$ (mismatch)
	$2$ (exact)
	$2$
	$[0, 99]$
	$8, 9, 88, 89, 98, 99$
	$6$
	$2$ (mismatch)
	$6$ (exact)
	$3$
	$[0, 999]$
	$2 + 4 + 8 = 14$ integers
	$14$
	$6$ (mismatch)
	$14$ (exact)
	

(Note: For $n = 0$, the range $[0, 10^0 - 1] = {0}$ contains $0$ qualifying integers, which equals $a(1) = 0$; hence $N(n) = a(n+1)$ holds for all $n \ge 0$, or equivalently, $a(n)$ counts qualifying integers in $[0, 10^{n-1} - 1]$ for all $n \ge 1$, matching the corrected indexing on Wajnberg's companion sequence A029858.) $\blacksquare$


________________


Independent Verification Script (Python)
def a(n):
    return (1 << n) - 2


for n in range(1, 7):
    count = sum(1 for k in range(10**n) if set(str(k)).issubset({'8', '9'}))
    assert count != a(n), f"Expected mismatch at n={n}"
    assert count == a(n + 1), f"Expected match with a(n+1) at n={n}"
    print(f"n={n}: count={count}, a(n)={a(n)}, a(n+1)={a(n+1)}")

________________


Ready-to-Paste OEIS Comment
Regarding Alexandre Wajnberg's Apr 25 2005 comment: with offset 0 (a(n) = 2^n - 2), the count of integers in [0, 10^n - 1] lacking digits 0..7 is a(n+1) = 2^(n+1) - 2 for all n >= 0 (not a(n); e.g., for n = 1, {8, 9} gives 2 = a(2) != a(1) = 0). Proof: Any such integer has length L in {1, ..., n} with all digits in {8, 9}, giving Sum_{L=1..n} 2^L = 2^(n+1) - 2 = a(n+1). Equivalently, for n >= 1, a(n) is the number of integers from 0 to 10^(n-1) - 1 lacking digits 0..7.