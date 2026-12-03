```python
from math import factorial, log
from time import monotonic

# Compute one normalized Gessel determinant at a time.  With
# G_h(x)=exp(-x)D_h(x), f=-xG'_h/G_h, the differentiated hard-edge
# sigma equation is x²f'''+xf''-h²f'+4ff'-2f-6x(f')²+4xf'=0.
# F[m]=(m!)²[x^m]f, Q[m]=(m!)²[x^m]G_h.  No surrogate or CRT.
start = monotonic()
sizes = (420, 600, 840, 960)
N = max(sizes)
S = []
for m in range(N+1):
    b = 1
    r = [1]
    for i in range(1, m//2+1):
        b = b*(m+1-i)//i
        r.append(b*b)
    S.append(r)

def exact(x,d):
    q,r = divmod(x,d)
    assert r == 0
    return q

def coeffs(h,n):
    F, Q = [0]*(n+1), [1]+[0]*n
    if n <= h:
        return Q
    F[h+1], Q[h+1] = h+1, -1
    for m in range(h+2,n+1):
        t = -(4*m-6)*m*m*F[m-1]
        v = 0
        for i in range(h+1,(m+1)//2):
            l = m-i
            w = S[m][i]
            t += (12*i*l-4*m)*w*F[i]*F[l]
            v += w*(F[i]*Q[l]+Q[i]*F[l])
        i = m//2
        if 2*i == m and i>h:
            w = S[m][i]*F[i]
            t += (6*i*i-2*m)*w*F[i]
            v += w*Q[i]
        F[m] = exact(t,m*((m-1)**2-h*h))
        Q[m] = exact(-F[m]-v,m)
    return Q

def weights(n):
    w = [factorial(n)]
    for i in range(1,n+1):
        w.append(exact(w[-1]*(n-i+1),i*i))
    return w

# Independent verification against the factorial-scaled Gessel/Toda
# recurrence, checking every coefficient for h<=22, m<=60.
M = 82
old,cur = [1]+[0]*M, [1]*(M+1)
W = [weights(m) for m in range(61)]
for h in range(1,23):
    q = coeffs(h,60)
    for m,w in enumerate(W):
        assert sum(u*v for u,v in zip(q,w)) == cur[m]
    nxt = []
    for m in range(len(cur)-1):
        s = 0
        for i in range(m//2+1):
            from math import comb
            s += (comb(m,i)-(comb(m,i-1) if i else 0))**2*cur[i]*cur[m+1-i]
        s -= sum(S[m][min(i,m-i)]*old[i]*nxt[m-i] for i in range(1,m+1))
        nxt.append(s)
    old,cur = cur,nxt
print("independent Gessel coefficient checks:",22*61,flush=True)

print("n k a/b first_R floor(1e6*rho_prev) floor(1e6*rho_stop)"
      " n*K0 n*Kstop/2^j c",flush=True)
for n in sizes:
    slopes = [(1,4),(1,3),(2,5),(9,20),(1,2)]
    if n<=600:
        slopes = [(1,12),(1,6)]+slopes
    J = 9
    targets = [(a,b,n*a//b) for a,b in slopes if not n*a%b]
    w = weights(n)
    cache = {}
    for a,b,k in targets:
        lo,hi = k-J-1,k+J+1
        for h in range(lo-1,hi+1):
            if h not in cache:
                q = coeffs(h,n)
                cache[h] = sum(x*y for x,y in zip(w,q))
        row = [cache[i]-cache[i-1] for i in range(lo,hi+1)]
        assert all(0<x<=w[0] for x in row)
        prev = None
        for j in range(J+1):
            if min(row)<0:
                i = next(i for i,v in enumerate(row) if v<0)
                print("EXACT NEGATIVE",n,lo+i,j,"bits",(-row[i]).bit_length(),
                      "seconds",monotonic()-start,flush=True)
                raise SystemExit
            i = k-lo
            A,B = row[i]**2,row[i-1]*row[i+1]
            assert B>0
            floor_ratio = 10**6*A//B
            scaled = n*log(A/B)/2**j
            if j==0:
                initial = scaled
            ok = floor_ratio>=2618034 or (floor_ratio==2618033 and (2*A-3*B)**2>=5*B*B)
            if ok or j==J:
                print(n,k,f"{a}/{b}",j if ok else "MISS",prev,floor_ratio,
                      f"{initial:.6f}",f"{scaled:.6f}",f"{2*b/a+b/(b-a):.6f}",
                      flush=True)
                break
            prev = floor_ratio
            row = [x*x-y*z for y,x,z in zip(row,row[1:],row[2:])]
            lo += 1
    print("seconds through",n,round(monotonic()-start,2),flush=True)
```
