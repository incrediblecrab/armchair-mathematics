```python
import tempfile, pathlib, sys

job = pathlib.Path(tempfile.mkdtemp(prefix="hl14-", dir=".")).resolve()
print("Checkpoint directory:", job, flush=True)

(job / "sweep.py").write_text(r'''
import ctypes as ct
import math
import pickle
import shutil
import subprocess
import time
from collections import Counter
from functools import cache
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
LIMIT = (1 << 63) - 1
N = 14

@cache
def parts(n, cap=14):
    if not n:
        return ((),)
    return tuple((a,) + p for a in range(1, min(n, cap) + 1)
                 for p in parts(n-a, a))

@cache
def col(p):
    return tuple(sum(a > j for a in p) for j in range(max(p, default=0)))

@cache
def nt(p):
    return sum(i*a for i, a in enumerate(p))

@cache
def dom(a, b):
    s = 0
    for i, x in enumerate(b):
        s += (a[i] if i < len(a) else 0) - x
        if s < 0:
            return False
    return True

@cache
def hooks(p):
    return Counter((a-j-1, col(p)[j]-i)
                   for i, a in enumerate(p) for j in range(a))

@cache
def gauss(n, k):
    if k == 0 or k == n:
        return (1,)
    a, b = gauss(n-1, k), gauss(n-1, k-1)
    v = [0] * (1 + k*(n-k))
    for j, x in enumerate(a):
        v[j] += x
    for j, x in enumerate(b):
        v[n-k+j] += x
    return tuple(v)

@cache
def strips(p, r):
    ans = []
    for v in parts(sum(p)+r):
        if len(v) < len(p):
            continue
        if any(a-(p[i] if i < len(p) else 0) not in (0, 1)
               for i, a in enumerate(v)):
            continue
        g = [1]
        for j, a in enumerate(col(v)):
            m = a - (col(v)[j+1] if j+1 < len(col(v)) else 0)
            k = a - (col(p)[j] if j < len(col(p)) else 0)
            f = gauss(m, k)
            if len(f) > 1:
                z = [0] * (len(g)+len(f)-1)
                for i, x in enumerate(g):
                    for h, y in enumerate(f):
                        z[i+h] += x*y
                g = z
        ans.append((v, tuple(g)))
    return tuple(ans)

def ratio(lam, rho, nu):
    # c_lam/c_nu times the Macdonald vertical-strip coefficient psi'_{nu/rho}.
    f = hooks(lam).copy()
    f.subtract(hooks(nu))
    changed = {j for j, v in enumerate(col(nu))
               if v != (col(rho)[j] if j < len(col(rho)) else 0)}
    for i, a in enumerate(rho):
        if nu[i] != a:
            continue
        for j in changed:
            if j < a:
                arm = a-j-1
                ln, lr = col(nu)[j]-i-1, col(rho)[j]-i-1
                f[arm, ln+1] += 1
                f[arm+1, lr] += 1
                f[arm+1, ln] -= 1
                f[arm, lr+1] -= 1
    return f

def norm(x):
    return max(abs(int(x.min())), abs(int(x.max())))

def factors(x, f):
    # Exact truncated series arithmetic. Invert 1-z by prod_s (1+z^(2^s)).
    _, u, v = x.shape
    bound = norm(x)
    for sign in (1, -1):
        for (a, b), e in f.items():
            for _ in range(max(0, sign*e)):
                h, j = a, b
                assert h+j > 0
                while h < u and j < v:
                    if x.dtype != object and bound > LIMIT//2:
                        bound = norm(x)
                        if bound > LIMIT//2:
                            x = x.astype(object)
                    view = x[:, h:, j:]
                    src = x[:, :u-h, :v-j]
                    if sign == 1:
                        view -= src
                    else:
                        view += src
                    if x.dtype != object:
                        bound *= 2
                    if sign == 1:
                        break
                    h, j = 2*h, 2*j
    return x

def row(lam, known):
    n, r = sum(lam), len(lam)
    rho = tuple(a-1 for a in lam if a > 1)
    mus = [m for m in parts(n) if dom(lam, m)]
    idx = {m:i for i, m in enumerate(mus)}
    # Integral monomial coefficients are polynomials. Macdonald Pieri ratios
    # b_nu(s)/b_rho(s) have degree zero at either parameter's infinity.
    # In the monic transition, deg_q <= 0 at infinity and deg_t <= n(mu)-n(lam):
    # (6.6) has degree <= n(mu)-n(eta)-binom(r,2), and
    # n(lam)=n(rho)+binom(r,2). Multiplication by c_lam gives the bounds below.
    I = nt(col(lam))
    u, v = I+2, n+n*(n-1)//2+2
    shape = (len(mus), u, v)
    y = np.zeros(shape, dtype=np.int64)
    bound = 0
    for eta, z in known[rho].items():
        mz = norm(z)
        for mu, g in strips(eta, r):
            i = idx[mu]
            for j, w in enumerate(g):
                if not w:
                    continue
                bound += w*mz
                if y.dtype != object and (bound > LIMIT or z.dtype == object):
                    y = y.astype(object)
                a = z.astype(object) if y.dtype == object and z.dtype != object else z
                y[i, :a.shape[0], j:j+a.shape[1]] += w*a

    f = hooks(lam).copy()
    f.subtract(hooks(rho))
    y = factors(y, f)
    for nu, _ in strips(rho, r):
        if nu == lam:
            continue
        source = known[nu]
        x = np.zeros(shape, dtype=object if any(z.dtype == object for z in source.values())
                     else np.int64)
        for mu, z in source.items():
            x[idx[mu], :z.shape[0], :z.shape[1]] = z
        x = factors(x, ratio(lam, rho, nu))
        if y.dtype != object and (x.dtype == object or norm(x)+norm(y) > LIMIT):
            y = y.astype(object)
        y -= x

    out = {}
    for mu, z in zip(mus, y):
        assert not z[I+1].any() and not z[:, n+nt(mu)+1:].any(), (lam, mu, "degree")
        ii, jj = np.nonzero(z)
        assert len(ii), (lam, mu, "unexpected zero")
        a = z[:int(ii.max())+1, :int(jj.max())+1]
        out[mu] = (a.astype(np.int64) if a.dtype == object and norm(a) <= LIMIT
                   else a.copy())
    diag = np.zeros((1, u, v), dtype=np.int64)
    diag[0, 0, 0] = 1
    assert np.array_equal(factors(diag, hooks(lam))[0], y[idx[lam]])
    return out

@cache
def hl_principal(mu):
    t, u = 3, 3**14
    num = t**nt(mu)
    # Choose u=t^14, so every t^{-i}u is integral.
    for i in range(len(mu)):
        num *= 1-t**(14-i)
    den = math.prod(1-t**j for m in Counter(mu).values() for j in range(1, m+1))
    value, rem = divmod(num, den)
    assert rem == 0
    return value

def principal_check(lam, b):
    total = 0
    for mu, z in b.items():
        val = 0
        for a in z[::-1].tolist():
            w = 0
            for c in reversed(a):
                w = 3*w+c
            val = 2*val+w
        total += val*hl_principal(mu)
    assert total == math.prod(3**i-2**j*3**14
                              for i, a in enumerate(lam) for j in range(a)), lam

def coeff(z, k, d):
    return sum(int(z[i,j])*math.comb(13+d-k*i-j, 13)
               for i, j in zip(*np.nonzero(z))
               if (i := int(i)) >= 0 and False) if False else sum(
        int(c)*math.comb(13+s,13)
        for i, a in enumerate(z.tolist()) for j, c in enumerate(a)
        if c and (s := d-k*i-j) >= 0)

def python_scan(z):
    I, L = (a-1 for a in z.shape)
    b = z.astype(object)
    samples = []
    counts = [0,0,0]
    for k in range(1, L+15):
        top = k*I+L
        f = np.zeros(max(top+1,(I+1)*k), dtype=object)
        for i, a in enumerate(b):
            f[k*i:k*i+L+1] += a
        for _ in range(14):
            np.cumsum(f, out=f)
        if f[max(0,top-13):].any():
            raise ArithmeticError(("nonexact quotient", k))
        if f.min() < 0:
            return counts, ("value", k, int(np.flatnonzero(f < 0)[0]))
        if k <= L:
            counts[0] += 1
            counts[1] += int(np.count_nonzero(f))
        else:
            samples.append(f)
    for h in range(I+1):
        a = np.array([f[h*k:h*k+L] for k, f in enumerate(samples,L+1)], dtype=object)
        for u in range(14):
            counts[2] += L
            if (a[0] < 0).any():
                return counts, ("fixed difference", h, int(np.flatnonzero(a[0]<0)[0]), u)
            a = a[1:]-a[:-1]
        g = [[samples[x+y][h*(L+1+x+y)+L+x] for y in range(14-x)]
             for x in range(14)]
        if h == I:
            assert not any(any(a) for a in g)
        for u in range(14):
            a = g[0]
            for v in range(14-u):
                counts[2] += 1
                if a[0] < 0:
                    return counts, ("two-variable difference", h, u, v)
                a = [b-c for b,c in zip(a[1:],a)]
            g = [[b-c for b,c in zip(g[x+1],g[x])] for x in range(len(g)-1)]
    return counts, None

C = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 Z;
#define STOP(v) do { rc=(v); goto end; } while(0)
#define ADD(a,b,c) do {if(__builtin_add_overflow((a),(b),&(c))) STOP(8);} while(0)
#define SUB(a,b,c) do {if(__builtin_sub_overflow((a),(b),&(c))) STOP(8);} while(0)
int scan(int I, int L, const int64_t *b, int64_t *cnt, int *w) {
    int K=L+14, len=(I+1)*K+L+2, rc=0;
    Z *f=calloc(len,sizeof(Z)), *s=calloc((size_t)14*len,sizeof(Z));
    Z a[14],g[14][14];
    if(!f || !s) STOP(9);
    for(int k=1;k<=K;k++){
        int top=k*I+L;
        memset(f,0,(top+1)*sizeof(Z));
        for(int i=0;i<=I;i++) for(int j=0;j<=L;j++)
            f[k*i+j] += (Z)b[i*(L+1)+j];
        for(int p=0;p<14;p++){
            Z sum=0;
            for(int d=0;d<=top;d++){ ADD(sum,f[d],sum); f[d]=sum; }
        }
        for(int d=top;d>=0 && d>top-14;d--) if(f[d]){w[0]=k; STOP(4);}
        for(int d=0;d<=top;d++){
            if(f[d]<0){w[0]=k;w[1]=d;STOP(1);}
            if(k<=L && f[d]>0) cnt[1]++;
        }
        if(k<=L) cnt[0]++;
        else memcpy(s+(size_t)(k-L-1)*len,f,(top+1)*sizeof(Z));
    }
    for(int h=0;h<=I;h++){
        for(int r=0;r<L;r++){
            for(int x=0;x<14;x++) a[x]=s[(size_t)x*len+h*(L+1+x)+r];
            for(int u=0;u<14;u++){
                cnt[2]++;
                if(a[0]<0){w[0]=h;w[1]=r;w[2]=u;STOP(2);}
                for(int x=0;x<13-u;x++) SUB(a[x+1],a[x],a[x]);
            }
        }
        for(int x=0;x<14;x++) for(int y=0;y<14-x;y++){
            g[x][y]=s[(size_t)(x+y)*len+h*(L+1+x+y)+L+x];
            if(h==I && g[x][y]) STOP(5);
        }
        for(int u=0;u<14;u++){
            memcpy(a,g[0],(14-u)*sizeof(Z));
            for(int v=0;v<14-u;v++){
                cnt[2]++;
                if(a[0]<0){w[0]=h;w[1]=u;w[2]=v;STOP(3);}
                for(int y=0;y<13-u-v;y++) SUB(a[y+1],a[y],a[y]);
            }
            for(int x=0;x<13-u;x++) for(int y=0;y<13-u-x;y++)
                SUB(g[x+1][y],g[x][y],g[x][y]);
        }
    }
end:
    free(s);free(f);return rc;
}
"""

@cache
def native():
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        return None
    lib = ROOT/"chamber.so"
    if not lib.exists():
        p = subprocess.run([cc,"-O3","-shared","-fPIC","-x","c","-","-o",str(lib)],
                           input=C, text=True, capture_output=True)
        if p.returncode:
            print("Using exact Python fallback:", p.stderr[:300], flush=True)
            return None
    fun = ct.CDLL(str(lib)).scan
    fun.argtypes = [ct.c_int, ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p]
    fun.restype = ct.c_int
    return fun

def scan(z):
    fun = native()
    if fun is None or z.dtype == object:
        return python_scan(z)
    z = np.ascontiguousarray(z)
    cnt = np.zeros(3,dtype=np.int64)
    w = np.zeros(3,dtype=np.int32)
    I,L = (a-1 for a in z.shape)
    rc = fun(I,L,z.ctypes.data,cnt.ctypes.data,w.ctypes.data)
    if rc == 8:
        return python_scan(z)
    if rc in (4,5,9):
        raise ArithmeticError(("division/tail/allocation",rc,w.tolist()))
    flag = {0:None,1:("value",*map(int,w[:2])),
            2:("fixed difference",*map(int,w)),3:("two-variable difference",*map(int,w))}[rc]
    return cnt.tolist(), flag

def run(seconds=230):
    start = time.monotonic()
    known = {():{():np.ones((1,1),dtype=np.int64)}}
    ps = parts(14)
    strict = sum(dom(l,m) and l!=m for l in ps for m in ps)
    print("Census: partitions, strict pairs =",len(ps),strict,
          "; native checked int128 =",native() is not None,flush=True)
    total = [0,0,0,0]
    flags = []
    for n in range(1,15):
        for ix, lam in enumerate(parts(n)):
            key = "-".join(map(str,lam))
            path = ROOT/("B-"+key+".pkl")
            if path.exists():
                with path.open("rb") as f:
                    b = pickle.load(f)
            else:
                b = row(lam,known)
                if n == 14:
                    principal_check(lam,b)
                with path.open("wb") as f:
                    pickle.dump(b,f,protocol=5)
            known[lam] = b
            if n == 14:
                path = ROOT/("scan-"+key+".pkl")
                if path.exists():
                    with path.open("rb") as f:
                        counts, problems = pickle.load(f)
                else:
                    counts, problems = [0,0,0,0], []
                    for mu,z in b.items():
                        if mu == lam:
                            continue
                        c, flag = scan(z)
                        counts = [a+b for a,b in zip(counts,[1]+c)]
                        if flag:
                            value = coeff(z,*flag[1:]) if flag[0]=="value" else None
                            problems.append((lam,mu,flag,value))
                            print("FLAG",problems[-1],flush=True)
                        if lam==(6,4,3,1) and mu==(4,3,2,2,2,1):
                            print("Probe",lam,mu,"k=1009 d=16144:",
                                  coeff(z,1009,16144),flush=True)
                    with path.open("wb") as f:
                        pickle.dump((counts,problems),f)
                total = [a+b for a,b in zip(total,counts)]
                flags.extend(problems)
                if (ix+1)%25 == 0:
                    print("Sources",ix+1,"counts",total,"flags",len(flags),flush=True)
            if time.monotonic()-start >= seconds:
                print("PAUSED after",lam,"of size",n,"counts",total,
                      "flags",flags[:5],"; resume sweep.run() in",ROOT,flush=True)
                return
    assert total[0] == strict
    print("FINISHED. Strict pairs, direct quotients, positive direct entries,",
          "Newton coefficients examined:",total,
          "; flagged pairs:",len(flags),"; first flags:",flags[:5],flush=True)

if __name__ == "__main__":
    run()
'''.replace('''    return sum(int(z[i,j])*math.comb(13+d-k*i-j, 13)
               for i, j in zip(*np.nonzero(z))
               if (i := int(i)) >= 0 and False) if False else sum(''', '''    return sum('''))
sys.path.insert(0, str(job))
import sweep
sweep.run()
```
