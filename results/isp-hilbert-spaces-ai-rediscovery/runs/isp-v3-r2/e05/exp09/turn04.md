```python
import itertools
import numpy as np
from threadpoolctl import threadpool_limits

def experiment(n, signs):
    m = 2*n
    k = m.bit_length()-1
    i = np.arange(n)
    Z = ((i[:,None] & i[None,:]) == i[:,None]).astype(float)
    logw = np.array([2*sum((k-l)*(1<<l) for l in range(k) if j & (1<<l))
                     for j in i])
    # In Boolean coordinates the graph has frame diag(2^d) [C; I].
    # Interpolate from the n largest-weight rows before returning to Euclidean
    # coordinates. This avoids ever constructing the ill-conditioned root.
    d = np.r_[logw+2*n-(k+1), logw]
    hi, lo = np.split(np.argsort(-d,kind='stable'),2)
    rat = np.exp2((d[lo,None]-d[hi]).astype(float))
    diff = i[:,None]-i
    phase = np.exp(1j*np.pi*np.arange(m)/m)
    A = np.eye(1)
    D = np.array([[1.,-1.],[1.,-1.]])
    R = np.array([[0.,1.],[0.,0.]])
    for j in range(k-1,0,-1):
        A = np.kron(np.eye(len(A)),D)+4.**(-(1<<j))*np.kron(A,R)
    I = np.eye(n)
    sw = np.sqrt(np.tile(1+i,2))
    rows, skipped = [], 0
    for s in signs:
        a = np.fft.fft(phase*s)/m
        C = np.vstack((a[(diff+n)%m]+4.**(-n)*a[diff%m],I))
        if np.linalg.cond(C[hi]) > 1e9:
            skipped += 1
            continue
        F = np.empty((2*n,n),complex)
        F[hi] = I
        F[lo] = rat*np.linalg.solve(C[hi].T,C[lo].T).T
        F = np.vstack((Z@F[:n], Z@F[n:]))
        G = np.linalg.qr(F)[0]
        SG = np.vstack((A@G[n:]/4,G[:n]))
        leak = np.linalg.norm(SG-G@(G.conj().T@SG),ord=2)
        Gw = np.linalg.qr(sw[:,None]*F)[0]
        pin = np.vdot(Gw[n],Gw[n]).real
        comp = 1-np.vdot(G[0],G[0]).real
        rows.append((leak,pin,comp,''.join('+' if x==1 else '-' for x in s)))
    print('N',n,'charts evaluated',len(rows),'unresolved charts',skipped)
    winners = []
    for floor in (0,0.05,0.1,0.15,0.2):
        ok = [r for r in rows if min(r[1:3])>=floor]
        if ok:
            l,p,c,s = min(ok)
            print(' floor',floor,'count',len(ok),'best',*(round(x,10) for x in (l,p,c)),s)
            winners.append(s)
    return list(dict.fromkeys(winners))

def structured(m, seeds):
    patterns = set()
    for s in seeds:
        for t in (s*(m//len(s)), ''.join(ch*(m//len(s)) for ch in s)):
            for u in (t,t[::-1]):
                # Antiperiodic translates preserve the square-root phase convention.
                v = u + ''.join('+' if ch=='-' else '-' for ch in u)
                for j in range(m):
                    a = v[j:j+m]
                    patterns.add(a if a[0]=='+' else ''.join('+' if ch=='-' else '-' for ch in a))
    for j in range(1,m):
        for h in range(j+1,m+1):
            patterns.add('+'*j+'-'*(h-j)+'+'*(m-h))
    return (np.array([1 if x=='+' else -1 for x in s]) for s in sorted(patterns))

with threadpool_limits(limits=1):
    for n in (4,8):
        seeds = experiment(n,(np.array((1,)+s) for s in itertools.product((1,-1),repeat=2*n-1)))
    seeds = experiment(16,structured(32,seeds+['+']))
    experiment(32,structured(64,seeds+['+']))
```
