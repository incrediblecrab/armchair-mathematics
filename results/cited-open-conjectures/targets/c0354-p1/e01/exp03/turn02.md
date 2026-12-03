```python
from functools import cache
from itertools import combinations
from math import comb

a = b = 48
P = Q = 32
n = 97

@cache
def T(d, k):
    return sum(comb(d, j) for j in range(max(k, 0), d + 1))

def kat(d):
    if d < 16:
        return 0
    m = d - (d - 16) % 2
    return (1 << (d-m)) * T(m, (m+16)//2)

B = max(kat(d)*kat(n-d) for d in range(n+1))
print("Product benchmark:", B, flush=True)

# A profile is exactly a subset of ceil(m/2)+1,...,m: these are
# the first inputs earning credits 1,2,... on the positive half.
def profile(m, hs):
    return tuple(sum((k >= h) - (m-k >= h) for h in hs) for k in range(m+1))

@cache
def marked(d, y):
    return tuple((k, comb(d, k)*comb(b-d, y-d+k))
                 for k in range(d+1) if 0 <= y-d+k <= b-d)

def ydist(d, z, hs):
    f = profile(d+z, hs)
    rows = []
    for e in (0, 1):
        for y in range(b+1):
            by_credit = {}
            for k, count in marked(d, y):
                u = f[k+z*e]
                by_credit[u] = by_credit.get(u, 0) + count
            rows.append(tuple(by_credit.items()))
    return rows

# Pack the histogram for every positive threshold in separate digits.
# Each count is <= 2^97. Offsetting a signed difference prevents borrowing.
W = 99
offset = 1 << n
mask = (1 << W)-1

@cache
def offset_vector(K):
    return sum(offset << (W*j) for j in range(K))

@cache
def xhist(A, z, e, u):
    m = A+z
    cumulative = [0]
    for k in range(A+1):  # zeros in the marked part of X
        cumulative.append(cumulative[-1]+comb(A,k)*T(a-A,P-u-A+k))
    def le(k):
        return cumulative[min(A+1, max(0,k+1))]
    pos = neg = 0
    shift = z*(1-e)
    for h in range(m, (m+1)//2, -1):
        pos = (pos << W) + cumulative[-1]-le(h-1-shift)
        neg = (neg << W) + le(m-h-shift)
    return pos, neg

def best_responses(A, z, rows, base, trace=False):
    m = A+z
    K = m//2
    hist = [{u:xhist(A,z,e,u) for u in set(u for row in rows[e*49:(e+1)*49]
                                             for u,_ in row)}
            for e in (0,1)]
    prev = [0]*(K+1)
    if trace:
        paths = [()]*(K+1)
    answers = []
    for i in range(1,K+1):
        # The ith threshold h adds sets with exactly Q-i zeros, and removes
        # sets with exactly Q+i-1 zeros at the reflected gate threshold.
        digits = offset_vector(K)
        for e in (0,1):
            H = hist[e]
            digits += sum(c*H[u][0] for u,c in rows[e*49+Q-i])
            if Q+i-1 <= b:
                digits -= sum(c*H[u][1] for u,c in rows[e*49+Q+i-1])
        digits >>= W*(i-1)
        curr = [0]*(K+1)
        if trace:
            newpaths = [()]*(K+1)
        for t in range(i,K+1):
            score = prev[t-1] + (digits & mask)-offset
            digits >>= W
            if t == i or score > curr[t-1]:
                curr[t] = score
                if trace:
                    newpaths[t] = paths[t-1]+((m+1)//2+t,)
            else:
                curr[t] = curr[t-1]
                if trace:
                    newpaths[t] = newpaths[t-1]
        prev = curr
        if trace:
            paths = newpaths
        answers.append((base+curr[K], paths[K]) if trace else base+curr[K])
    return answers

def direct(f, g):
    D, zx, hs = f
    A, zy, js = g
    F, G = profile(D+zx,hs), profile(A+zy,js)
    return sum(comb(A,i)*comb(D,j)*
               T(a-A,P-F[j+zx*e]-i)*
               T(b-D,Q-G[A-i+zy*(1-e)]-D+j)
               for e in (0,1) for i in range(A+1) for j in range(D+1))

widths = [(d,z) for d in range(49) for z in (0,1) if d+z >= 2]
off = (0,0,())
def first_gates():
    yield off
    for d,z in widths:
        m = d+z
        hs = range((m+1)//2+1,m+1)
        for cap in range(1,(m//2 if m <= 12 else 1)+1):
            for selected in combinations(hs,cap):
                yield (d,z,selected)

gcount = [1, sum((d+z)//2 for d,z in widths),
          sum(2**((d+z)//2)-1-(d+z)//2 for d,z in widths)]
best = {}
nf = [0,0,0]
def record(fc,gc,N,f,A,z,cap):
    key = (fc,gc)
    if key not in best or N > best[key][0]:
        best[key] = (N,f,A,z,cap)

def solve():
    for f in first_gates():
        D,zx,hs = f
        fc = min(2,len(hs))
        nf[fc] += 1
        rows = ydist(*f)
        base = sum(c*T(a,P-u) for e in (0,1) for y in range(Q,b+1)
                   for u,c in rows[e*49+y])
        record(fc,0,base,f,0,0,0)
        for A,z in widths:
            scores = best_responses(A,z,rows,base)
            record(fc,1,scores[0],f,A,z,1)
            if len(scores)>1:
                N = max(scores[1:])
                record(fc,2,N,f,A,z,scores.index(N,1)+1)
            if max(scores) > B:
                cap = scores.index(max(scores))+1
                N, js = best_responses(A,z,rows,base,True)[cap-1]
                g = (A,z,js)
                assert direct(f,g) == N
                print("COUNTEREXAMPLE:", f,g,N,B,N-B,flush=True)
                return
    print("Completed fixed-profile counts and unrestricted response counts (caps 0,1,>=2):",nf,gcount)
    for (fc,gc),(N,f,A,z,cap) in sorted(best.items()):
        g = off
        if cap:
            rows = ydist(*f)
            base = direct(f,off)
            value, js = best_responses(A,z,rows,base,True)[cap-1]
            assert N == value
            g = (A,z,js)
        assert direct(f,g) == N
        print("caps", (fc,gc), "ordered representations",nf[fc]*gcount[gc],
              "max N-B",N-B,"X gate",f,"Y gate",g)
solve()
```
