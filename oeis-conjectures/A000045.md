OEIS A000045 — Complete Proof of Gerald McGarvey's Conjecture (Jul 21, 2004)
* Sequence: A000045 (Internal Format | Draft Check)
* Definition: Fibonacci numbers $F(n) = F(n-1) + F(n-2)$ with $F(0) = 0, F(1) = 1$ (offset 0,4).
* Status Verification (2026-11-29): Verified live on https://oeis.org/A000045/internal (last modified Nov 13, 2026) — still open with zero settling comments or proofs in %C, %F, or %H. (Note: Please perform a 1-click check of https://oeis.org/draft/A000045 before submitting, as the sandbox VM shell went offline mid-run and automated browse cannot access /draft/ URLs.)
* Verdict: PROVED (TRUE, with sharp if-and-only-if endpoints)


________________


Conjecture Statement (Verbatim from A000045 %F)
Conjecture: for all c such that 2-phi <= c < 2*(2-phi) we have F(n) = floor(phi*a(n-1)+c) for n > 2. - _Gerald McGarvey_, Jul 21 2004


where $\phi = \frac{1 + \sqrt{5}}{2}$ is the golden ratio (A001622) and $a(n) = F(n)$.


________________


Theorem & Complete Rigorous Proof
Theorem. Let $\phi = \frac{1+\sqrt{5}}{2}$ and let $c \in \mathbb{R}$. Then $$F(n) = \lfloor \phi F(n-1) + c \rfloor \quad \text{for all integers } n > 2$$ if and only if $$2 - \phi \le c < 2(2 - \phi).$$
Proof
Let $\bar{\phi} = \frac{1-\sqrt{5}}{2} = 1 - \phi = -\phi^{-1}$. By Binet's formula, for every integer $k \ge 0$, $$F(k) = \frac{\phi^k - \bar{\phi}^k}{\sqrt{5}}.$$


For any integer $n \ge 1$, compute the exact difference $\Delta(n) := \phi F(n-1) - F(n)$: $$\begin{aligned} \Delta(n) = \phi F(n-1) - F(n) &= \frac{\phi^n - \phi \bar{\phi}^{n-1}}{\sqrt{5}} - \frac{\phi^n - \bar{\phi}^n}{\sqrt{5}} \ &= \frac{\bar{\phi}^{n-1}(\bar{\phi} - \phi)}{\sqrt{5}} \ &= \frac{\bar{\phi}^{n-1}(-\sqrt{5})}{\sqrt{5}} \ &= -\bar{\phi}^{n-1} = -(-\phi^{-1})^{n-1} = (-1)^n \phi^{-(n-1)}. \end{aligned}$$


By the definition of the floor function, for a given integer $n \ge 3$, we have $\lfloor \phi F(n-1) + c \rfloor = F(n)$ if and only if $$0 \le (\phi F(n-1) - F(n)) + c < 1 \iff 0 \le (-1)^n \phi^{-(n-1)} + c < 1,$$ which is equivalent to $$-(-1)^n \phi^{-(n-1)} \le c < 1 - (-1)^n \phi^{-(n-1)}. \tag{1}$$


We analyze $(1)$ by the parity of $n \ge 3$:


1. Odd $n \ge 3$ ($n = 3, 5, 7, \dots$): Here $(-1)^n = -1$, so $(1)$ becomes $$\phi^{-(n-1)} \le c < 1 + \phi^{-(n-1)}.$$ Since $\phi > 1$, the sequence $\phi^{-(n-1)}$ is strictly decreasing and positive. Therefore, the intersection of these intervals over all odd $n \ge 3$ is $$\left[\phi^{-2},, 1\right] \quad \text{intersected with } c < 1 + \phi^{-(n-1)} \text{ for all odd } n \ge 3,$$ whose tightest lower bound occurs at $n = 3$: $c \ge \phi^{-2}$.


2. Even $n \ge 4$ ($n = 4, 6, 8, \dots$): Here $(-1)^n = +1$, so $(1)$ becomes $$-\phi^{-(n-1)} \le c < 1 - \phi^{-(n-1)}.$$ Since $\phi^{-(n-1)}$ is strictly decreasing and positive, the tightest upper bound occurs at $n = 4$: $c < 1 - \phi^{-3}$.


Combining both parities, $(1)$ holds for all $n \ge 3$ if and only if $$\phi^{-2} \le c < 1 - \phi^{-3}. \tag{2}$$ (Indeed, for all $c$ in $[\phi^{-2}, 1 - \phi^{-3})$: for odd $n \ge 3$, $\phi^{-(n-1)} \le \phi^{-2} \le c < 1 - \phi^{-3} < 1 < 1 + \phi^{-(n-1)}$; for even $n \ge 4$, $-\phi^{-(n-1)} < 0 < \phi^{-2} \le c < 1 - \phi^{-3} \le 1 - \phi^{-(n-1)}$.)


Finally, we express both endpoints in terms of $\phi$ using $\phi^2 = \phi + 1$ (so $\phi^{-1} = \phi - 1$):


* Lower endpoint: $$\phi^{-2} = 1 - \phi^{-1} = 1 - (\phi - 1) = 2 - \phi.$$
* Upper endpoint: $$\phi^{-3} = \phi^{-1} - \phi^{-2} = (\phi - 1) - (2 - \phi) = 2\phi - 3,$$ hence $$1 - \phi^{-3} = 1 - (2\phi - 3) = 4 - 2\phi = 2(2 - \phi).$$


Substituting into $(2)$ yields $$2 - \phi \le c < 2(2 - \phi),$$ completing the proof (and showing both endpoints are sharp: $c < 2 - \phi$ fails at $n = 3$ since $\phi F(2) + c < \phi + (2-\phi) = 2 = F(3)$, and $c \ge 2(2 - \phi)$ fails at $n = 4$ since $\phi F(3) + c \ge 2\phi + (4 - 2\phi) = 4 > 3 = F(4)$). $\blacksquare$


________________


Independent Verification Script (Python / SymPy)
import sympy as sp


phi = (1 + sp.sqrt(5)) / 2
c_lo = 2 - phi
c_hi = 2 * (2 - phi)


assert sp.simplify(phi**(-2) - c_lo) == 0
assert sp.simplify((1 - phi**(-3)) - c_hi) == 0


for n in range(3, 50):
    lhs = sp.simplify(phi * sp.fibonacci(n - 1) - sp.fibonacci(n))
    rhs = sp.simplify((-1)**n * phi**(-(n - 1)))
    assert lhs == rhs
    assert sp.floor(phi * sp.fibonacci(n - 1) + c_lo) == sp.fibonacci(n)
    assert sp.floor(phi * sp.fibonacci(n - 1) + (c_lo + c_hi) / 2) == sp.fibonacci(n)


# Sharpness checks
assert sp.floor(phi * sp.fibonacci(3) + c_hi) == 4 != sp.fibonacci(4)  # fails at n=4
assert sp.floor(phi * sp.fibonacci(2) + c_lo - sp.Rational(1, 1000)) == 1 != sp.fibonacci(3)  # fails at n=3
print("All symbolic and sharpness checks passed!")

________________


Ready-to-Paste OEIS Comment
Gerald McGarvey's Jul 21 2004 conjecture is true (and in fact holds if and only if 2 - phi <= c < 2*(2 - phi)). Proof: Using Binet's formula with bar{phi} = 1 - phi = -1/phi, we have phiF(n-1) - F(n) = -bar{phi}^(n-1) = (-1)^n * phi^(-(n-1)). Thus floor(phiF(n-1) + c) = F(n) iff 0 <= (-1)^n * phi^(-(n-1)) + c < 1. For odd n >= 3 this requires c >= phi^(-(n-1)) (tightest at n = 3: c >= phi^(-2) = 2 - phi) and c < 1 + phi^(-(n-1)); for even n >= 4 this requires c >= -phi^(-(n-1)) and c < 1 - phi^(-(n-1)) (tightest at n = 4: c < 1 - phi^(-3) = 4 - 2phi = 2(2 - phi)). Hence the identity holds for all n > 2 iff 2 - phi <= c < 2*(2 - phi).