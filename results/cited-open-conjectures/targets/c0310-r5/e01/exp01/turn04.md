```python
from math import comb, factorial, lcm, prod
from operator import mul
import sys
sys.set_int_max_str_digits(0)

def scan(v, R, lo, hi, K):
    N = hi + (1+v)*(R-1)
    L = lcm(*range(1, N+1))
    powers = [(-L)**j for j in range(K+1)]
    e = [1] + [0]*K
    cur = []
    for n in range(N+1):
        if n:
            w = L//n
            for j in range(min(n,K), 0, -1):
                e[j] += w*e[j-1]
        if n >= lo:
            # m_n(Lz)/n! = sum_j e_j(L/1,...,L/n) ((n+1)z)^j (1-Lz)^(n-j).
            a = [e[j]*(n+1)**j for j in range(min(n,K)+1)]
            cur.append([sum(a[j]*comb(n-j,k-j)*powers[k-j] for j in range(k+1))
                        if k <= n else 0 for k in range(K+1)])
    prev = [[1]+[0]*K]*len(cur)
    count = zeros = drops = 0
    ratios = []
    for h in range(1, R):
        r = h+1
        nxt = []
        # Entries at rank h store H_h(s; Lz) / prod_{j<h} j! (s+vj)!.
        for i in range(len(cur)-1-v):
            s = lo+i
            a, b = cur[i], cur[i+1+v]
            c, f = cur[i+1], cur[i+v]
            d = prev[i+1+v]
            hd = [h*y for y in d]
            q = []
            for k in range(K+1):
                n1 = sum(map(mul, a[:k+1], b[k::-1]))
                n2 = sum(map(mul, c[:k+1], f[k::-1]))
                z = (s+v*h+1)*n1 - (s+1)*n2 - sum(map(mul, q, hd[k:0:-1]))
                x, rem = divmod(z, hd[0])
                assert rem == 0
                q.append(x)
            assert q[0] == v**(r*(r-1)//2)
            nxt.append(q)
            if s > hi:
                continue
            D = r*s + (1+v)*r*(r-1)//2
            stop = min(K, D//2)
            count += stop+1
            for k,x in enumerate(q[:stop+1]):
                if x < 0:
                    fac = prod(factorial(j)*factorial(s+v*j) for j in range(r))
                    value, rem = divmod(x*fac, L**k)
                    assert rem == 0
                    print("NEGATIVE (u,v,r,s,k), D, coefficient:", (1,v,r,s,k), D, value, flush=True)
                    raise SystemExit
                zeros += x == 0
                drops += k > 0 and x < L*q[k-1]
            if s == lo and r in (16,24,32,40,R):
                k = min(r-1,stop)
                if q[k-1] > 0:
                    ratios.append((r,s,k,q[k]//(L*q[k-1])))
            if (v,r,s) == (1,5,0):
                fac = prod(factorial(j)**2 for j in range(r))
                assert q[4]*fac == 4568858480*L**4
        prev, cur = cur, nxt
    print("(u,v,R,lo,hi,K), minors, half-coefficients, zeros, adjacent drops:",
          (1,v,R,lo,hi,K),(R-1)*(hi-lo+1),count,zeros,drops,flush=True)
    print("(r,s,k,floor of ordinary coefficient ratio c_k/c_{k-1}):",ratios,flush=True)

scan(1, 48, 0, 0, 47)
for lo in (511,1023,4095):
    scan(2, 24, lo, lo+3, 6)
```
