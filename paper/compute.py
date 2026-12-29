"""Completion times of the limiting mode system for two layers.

For aligned balanced starts of vanishing size the fractions c_i of the modes
follow K_p(c_i) = min(K_p(1), s_i^kappa S) with one clock S, and dt = N dS up
to the last completion (p > L). The program
integrates this system for L = 2 and singular values 2 and 1, and divides the
time at which the last mode completes by the speed limit.
"""

from bisect import bisect_right

from ouropen_emit import Emitter

L = 2
SING = (2.0, 1.0)


class Clock:
    """The function K_p on [0, 1], tabulated on a grid fine at both ends."""

    def __init__(self, p, n=20000, m=8):
        self.p = p
        grid = [(i / n)**m / ((i / n)**m + (1 - i / n)**m)
                for i in range(n + 1)]
        # 1 - c without cancellation
        rest = [(1 - i / n)**m / ((i / n)**m + (1 - i / n)**m)
                for i in range(n + 1)]
        rate = [0.0] * (n + 1)
        for i in range(1, n):
            z, a, b = i / n, (i / n)**m, (1 - i / n)**m
            slope = m * a * b / (z * (1 - z)) / (a + b)**2
            gap = rest[i] * sum(grid[i]**k for k in range(L))
            rate[i] = slope * (grid[i]**(L - 1) * gap)**(-1 / (p - 1))
        total, self.value = 0.0, [0.0]
        for i in range(n):
            total += (rate[i] + rate[i + 1]) / (2 * n)
            self.value.append(total)
        self.grid, self.rest = grid, rest

    def fraction(self, k):
        """Return (c, 1 - c) with K_p(c) = k, and (1, 0) after completion."""
        if k >= self.value[-1]:
            return 1.0, 0.0
        i = max(bisect_right(self.value, k) - 1, 0)
        w = (k - self.value[i]) / (self.value[i + 1] - self.value[i])
        return tuple(x[i] + w * (x[i + 1] - x[i])
                     for x in (self.grid, self.rest))


def last_ratio(p):
    """Return the last completion time divided by the speed limit."""
    clock = Clock(p)
    q = p / (p - 1)
    kappa = (2 * L - p) / (L * (p - 1))

    def norm(clock_time):
        total = 0.0
        for s in SING:
            c, gap = clock.fraction(s**kappa * clock_time)
            gap *= sum(c**k for k in range(L))
            total += (s**((2 * L - 1) / L) * c**(L - 1) * gap)**q
        return total**(1 / p)

    end = max(clock.value[-1] / s**kappa for s in SING)
    n = 20000
    time = sum(norm(end * (i + 0.5) / n) for i in range(n)) * end / n
    limit = sum(s**(p / L) for s in SING)**(1 / p)
    return time / limit


out = Emitter()
ratio = {p: last_ratio(p) for p in (3, 4, 8)}
out.check('attained at p = 2L', abs(ratio[4] - 1) < 1e-5)
out.check('missed at p = 3 and p = 8', min(ratio[3], ratio[8]) > 1.001)
out.emit('ratiothree', ratio[3], fmt='.4f')
out.emit('ratioeight', ratio[8], fmt='.4f')
out.save()
