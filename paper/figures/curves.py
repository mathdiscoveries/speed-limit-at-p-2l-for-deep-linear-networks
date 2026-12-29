"""Learning curves of three modes in the limit of vanishing starts, L = 2."""
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from scipy.special import betainc, betaincinv, beta

L = 2
sing = np.array([4.0, 2.0, 1.0])
navy, teal, rust = '#102f49', '#00766c', '#a3421e'


def curves(p, n=20001):
    """Return times over the speed limit and learned fractions c^L."""
    a, b = 1 / L - (L - 1) / (L * (p - 1)), 1 - 1 / (p - 1)
    q, kappa = p / (p - 1), (2 * L - p) / (L * (p - 1))
    top = beta(a, b) / L
    clock = np.linspace(0, (top / sing**kappa).max(), n)
    part = np.minimum(np.outer(sing**kappa, clock) / top, 1)
    y = betaincinv(a, b, part)
    y[part == 1] = 1
    grad = sing[:, None]**((2 * L - 1) / L) * y**((L - 1) / L) * (1 - y)
    norm = (grad**q).sum(0)**(1 / p)
    step = np.diff(clock) * (norm[1:] + norm[:-1]) / 2
    time = np.concatenate([[0], np.cumsum(step)])
    limit = (sing**(p / L)).sum()**(1 / p)
    assert abs(betainc(a, b, y[0, n // 3]) - part[0, n // 3]) < 1e-6
    return time / limit, y


plt.rcParams.update({'font.size': 8.5, 'font.family': 'DejaVu Sans',
                     'axes.edgecolor': navy, 'text.color': navy,
                     'axes.labelcolor': navy, 'xtick.color': navy,
                     'ytick.color': navy})
fig, axes = plt.subplots(1, 3, figsize=(7.2, 2.18), sharey=True)
titles = ('$p=3$: larger ones first', '$p=4=2L$: all together',
          '$p=12$: smaller ones first')
for ax, p, title in zip(axes, (3, 4, 12), titles):
    t, y = curves(p)
    ax.axvline(1, color='0.55', lw=1, ls=(0, (4, 3)), zorder=1)
    for row, color, s, style in zip(y, (navy, teal, rust), (4, 2, 1),
                                    ('-', (0, (5, 2)), (0, (1, 1.4)))):
        ax.plot(np.append(t, 1.25), np.append(row, 1), color=color, lw=2,
                ls=style, label=f'$s={s}$', zorder=3)
    ax.set(xlim=(0, 1.2), ylim=(0, 1.06), xticks=(0, 0.5, 1))
    ax.set_title(title, fontsize=9.5, weight='bold', color=navy, pad=5)
    ax.set_xlabel('time / speed limit', labelpad=2)
    ax.spines[['top', 'right']].set_visible(False)
    print(p, 'last completion', t[-1])
axes[0].set_ylabel('learned fraction')
axes[0].set_yticks((0, 0.5, 1))
axes[1].legend(frameon=False, loc='upper left', fontsize=8.5,
               handlelength=2.2)
fig.subplots_adjust(0.068, 0.272, 0.995, 0.892, wspace=0.1)
fig.text(0.5315, 0.02, 'Two layers ($L=2$), target with singular values '
         '$s=4,2,1$, aligned balanced starts of vanishing size',
         ha='center', fontsize=8.5)
fig.savefig(Path(__file__).with_name('curves.png'), dpi=360)
