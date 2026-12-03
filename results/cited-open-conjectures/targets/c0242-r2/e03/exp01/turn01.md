```python
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

source = r"""
#include <assert.h>
#include <stdio.h>

typedef unsigned long long U;
typedef __uint128_t W;
#define M 1000000
#define P ((1ULL << 61) - 1)
static unsigned char composite[2*M+3];
static U stats[4][7];

static inline U reduce_once(U x) { return x >= P ? x-P : x; }
static inline U mul(U x, U y) {
    W z = (W)x*y;
    return reduce_once(((U)z & P) + (U)(z >> 61));
}
static U inverse(U a) {
    U e=P-2, r=1;
    while (e) {
        if (e & 1) r=mul(r,a);
        a=mul(a,a);
        e >>= 1;
    }
    return r;
}

int main(void) {
    int limit=2*M+2;
    composite[0]=composite[1]=1;
    for (int i=2; i*i<=limit; ++i)
        if (!composite[i])
            for (int j=i*i; j<=limit; j+=i) composite[j]=1;

    U den[501], num[501], prefix[501];
    for (U m=1; m<=M; ++m) {
        U *s=stats[(m-1)/250000];
        if (!composite[2*m-1] || !composite[2*m] ||
            !composite[2*m+1] || !composite[2*m+2]) {
            ++s[0];
            continue;
        }
        ++s[1];
        U a=1, b=1, acc=1;
        int count=0;
        for (U u=2; u*u<m; u+=2) {
            /* a/b = C_u/C_0; update by two consecutive binomial ratios. */
            a=mul(a,(m-u+1)*(m-u+2));
            b=mul(b,(m+u-1)*(m+u));
            U twice=reduce_once(a+a);
            den[count]=reduce_once(twice+P-b);
            num[count]=mul(twice,u*u);
            assert(num[count]!=0);
            prefix[count]=acc;
            if (den[count]) acc=mul(acc,den[count]);
            else ++s[3];
            ++count;
        }
        s[2]+=count;
        if (!count) continue;
        U back=inverse(acc);
        for (int i=count-1; i>=0; --i) {
            if (!den[i]) continue;
            U u=2ULL*(i+1);
            U z=mul(num[i],mul(back,prefix[i]));
            back=mul(back,den[i]);
            assert(mul(z,den[i])==num[i]);
            if (z<=u*u || z>m*m) continue;
            ++s[4];
            U lo=u+1, hi=m;
            while (lo<hi) {
                U mid=(lo+hi)/2;
                if (mid*mid<z) lo=mid+1; else hi=mid;
            }
            if (lo*lo!=z) continue;
            ++s[5];
            if (lo & 1) continue;
            ++s[6];
            printf("candidate %llu %llu %llu\n",m,u,lo);
        }
        assert(back==1);
    }
    for (int j=0; j<4; ++j) {
        printf("range %d %d",250000*j+1,250000*(j+1));
        for (int k=0; k<7; ++k) printf(" %llu",stats[j][k]);
        puts("");
    }
    return 0;
}
"""

with TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "five_jumps")
    subprocess.run(["cc", "-O3", "-std=c99", "-x", "c", "-", "-o", exe],
                   input=source, text=True, check=True, timeout=30)
    lines = subprocess.check_output([exe], text=True, timeout=240).splitlines()

def original_moments(m, u, v, c0, cu, cv):
    n = 2*m+1
    jumps = (m-v, m-u, m, m+u, m+v)
    weights = (cv, cu, c0, cu, cv)
    falling = []
    for r in range(4):
        # The tail starting at b+1 contributes to the falling-factorial
        # moment (-1)^(b+1) * n/(n-r) * (b)_r * binom(n-1,b).
        total = sum((-1)**(i+b+1) * w * prod(b-h for h in range(r))
                    for i, (b,w) in enumerate(zip(jumps, weights)))
        value, rem = divmod(n*total, n-r)
        assert rem == 0
        falling.append(value)
    a,b,c,d = falling
    return (a, b, b+c, b+3*c+d)

def one_intervals(m,u,v):
    return ((m-v+1,m-u), (m+1,m+u), (m+v+1,2*m+1))

m,u,v = 13,2,6
intervals = one_intervals(m,u,v)
control = tuple(sum((-1)**k * comb(2*m+1,k) * k**j
                    for l,h in intervals for k in range(l,h+1))
                for j in range(4))
assert control == original_moments(m,u,v,*(comb(2*m,m-w) for w in (0,u,v)))
print("direct moment control (m,u,v)=(13,2,6):", control)

print("range columns: first_m last_m prime_excluded searched_sizes pairs "
      "zero_denominators in_range_residues square_residues even_square_residues")
totals = [0]*7
hits = 0
for line in lines:
    tag, *nums = line.split()
    if tag == "range":
        print(line)
        totals = [a+int(b) for a,b in zip(totals,nums[2:])]
    else:
        assert tag == "candidate"
        m,u,v = map(int,nums)
        c0,cu,cv = (comb(2*m,m-w) for w in (0,u,v))
        row0 = 2*(cu-cv) == c0
        row2 = u*u*cu == v*v*cv
        print("integer checks (m,u,v), row0, row2:", (m,u,v), row0, row2)
        if row0 and row2:
            moments = original_moments(m,u,v,c0,cu,cv)
            print("n, inclusive intervals with F=1, original m_0..m_3:",
                  2*m+1, one_intervals(m,u,v), moments)
            assert moments == (0,0,0,0)
            hits += 1
assert totals[0]+totals[1] == 1_000_000
print("totals:", *totals, "certified counterexamples:", hits)
```
