```python
from itertools import permutations
from bisect import bisect_left
from math import factorial
from time import monotonic
import sys
sys.set_int_max_str_digits(0)

# L_p(t) = integral over U(k) of e_p(U) Tr(U)^t conj(Tr(U))^(t+p).
# Thus L_0(t)=M(t,k). The integer recurrence, in ascending p, is
# (t+p(k+1-p))L_p(t) = t(p+1)L_{p+1}(t-1)+(t+p)(k+1-p)L_{p-1}(t).
# L_p(0)=1; the p=0 and p=k updates simplify.
width = 42
states = [None] + [[1]*(k+1) for k in range(1, width+1)]
rows = {}
last = 0

def advance(t):
    row = [0]
    for k in range(1, width+1):
        a = states[k]
        a[0] = a[1]
        for p in range(1, k):
            b = k+1-p
            v = t*(p+1)*a[p+1] + (t+p)*b*a[p-1]
            den = t+p*b
            if t <= 12:
                assert v % den == 0
            a[p] = v // den
        a[k] = a[k-1]
        row.append(a[0])
    if t <= width:
        assert row[t] == factorial(t)
    if t <= 8:
        freq = [0]*(t+1)
        for perm in permutations(range(t)):
            tails = []
            for v in perm:
                j = bisect_left(tails,v)
                if j == len(tails):
                    tails.append(v)
                else:
                    tails[j] = v
            freq[len(tails)] += 1
        assert all(row[k] == sum(freq[:k+1]) for k in range(1,width+1))
    bits = [x.bit_length() for x in row]
    sh = [max(0,h-160) for h in bits]
    rows[t] = row, bits, sh, [x >> z for x,z in zip(row,sh)]

def dot_exact(a,b,l):
    x,y = rows[a][0],rows[b][0]
    return sum(x[i]*y[l-i] for i in range(1,l))

def dot_low(a,b,l,E):
    _,_,s,x = rows[a]
    _,_,t,y = rows[b]
    out = 0
    for i in range(1,l):
        j = l-i
        h = E-s[i]-t[j]
        z = x[i]*y[j]
        out += z >> h if h >= 0 else z << -h
    return out

def diagonals(u,g,ls,exact):
    a,b,c,f = u,u+g+2,u+1,u+g+1
    out = {}
    for l in ls:
        if exact:
            E = 0
        else:
            ba,bb,bc,bf = (rows[v][1] for v in (a,b,c,f))
            H = max(max(ba[i]+bb[l-i], bc[i]+bf[l-i]) for i in range(1,l))
            E = max(0,H-150)
        if E == 0:
            A = dot_exact(a,b,l)
            B = dot_exact(c,f,l)
            err = 0
        else:
            A = dot_low(a,b,l,E)
            B = dot_low(c,f,l,E)
            # Each truncated product is a lower bound. Before the final
            # floor its absolute error is < 2^(H+1-160) < 2^E.
            # Thus each dot misses by < 2(l-1) units of 2^E, one-sided.
            err = 2*(l-1)
        out[l] = (A-B,B,err,E)
    return out

def combine(z,d):
    E = min(z[l][3] for l in (d,d-1,d-2))
    def scaled(l):
        x,b,e,h = z[l]
        return x<<(h-E), b<<(h-E), e<<(h-E)
    c,b,e = scaled(d)
    f,v,h = scaled(d-1)
    j,w,i = scaled(d-2)
    return E,c+j,e+i,2*f,2*h,b+w-2*v,e+i+2*h

def at(u,g,d):
    return combine(diagonals(u,g,(d,d-1,d-2),True),d)

def actual(a,b,d):
    x,y = rows[a][0],rows[b][0]
    return sum((x[i]-x[i-1])*(y[d-i]-y[d-i-1]) for i in range(1,d))

def witness(u,g,d):
    A,B = actual(u,u+g+2,d),actual(u+1,u+g+1,d)
    assert A < B
    print("COUNTEREXAMPLE m,n,d,A,B:",u+1,u+g+1,d,A,B,flush=True)
    raise SystemExit

def scan():
    global last
    start = monotonic()
    live = {(g,d) for g in (0,1,7,8) for d in (42,43)}
    prev,stats = {},{key:[0,0,None,None] for key in live}
    for u in range(1,20001):
        while last < u+max(g for g,d in live)+2:
            last += 1
            advance(last)
        rows.pop(u-3,None)
        for g in (0,1,7,8):
            ds = [d for d in (42,43) if (g,d) in live]
            if not ds:
                continue
            ls = sorted({d-j for d in ds for j in (0,1,2)})
            z = diagonals(u,g,ls,u<=64)
            for d in ds:
                key = g,d
                K = (((d-1)**2)//4)**2
                E,S,s,T,t,B,b = combine(z,d)
                D,e = S-T,s+t
                if (e and abs(D)<=e) or T<=t or (b and B<=b):
                    E,S,s,T,t,B,b = at(u,g,d)
                    D,e = S-T,0
                if D+e<0:
                    witness(u,g,d)
                assert D-e>=0 and T-t>0
                if key in prev:
                    F,Q,q = prev[key]
                    h = min(E,F)
                    lo = ((S-s)<<(E-h)) - ((K*(Q+q))<<(F-h))
                    hi = ((S+s)<<(E-h)) - ((K*(Q-q))<<(F-h))
                    if lo<0<=hi:
                        lo = at(u,g,d)[1]-K*at(u-1,g,d)[1]
                    if lo>=0:
                        v = u-1
                        _,Q,_,V,_,B0,_ = at(v,g,d)
                        R = at(u,g,d)[1]
                        A0 = actual(v,v+g+2,d)
                        assert B0 == actual(v+1,v+g+1,d)
                        assert A0-B0 == Q-V >= 0 and V>0 and R>=K*Q
                        prior = at(v-1,g,d)[1] if v>1 else None
                        if prior is not None:
                            assert Q<K*prior
                        j = Q.bit_length()-V.bit_length()
                        logratio = j-int(Q<(V<<j))
                        print("CERT",{"d":d,"g":g,"first_stop_u":v,"K":K,
                              "prefix_u=1..stop [zeros,positives,min_floor(1e9*D/B)_among_positives,first_m_at_min]":stats[key],
                              "floor_log2(S/T)":logratio,
                              "floor_1e9_growth_excess":10**9*(R-K*Q)//(K*Q),
                              "previous_floor_1e9_growth_excess":10**9*(Q-K*prior)//(K*prior) if prior else None},
                              flush=True)
                        live.remove(key)
                        continue
                prev[key] = E,S,s
                st = stats[key]
                if D==0:
                    st[0] += 1
                else:
                    st[1] += 1
                    if B-b>0:
                        low = 10**9*(D-e)//(B+b)
                        if st[2] is None or low<st[2]:
                            high = 10**9*(D+e)//(B-b)
                            if high!=low:
                                _,X,_,Y,_,Z,_ = at(u,g,d)
                                low = 10**9*(X-Y)//Z
                            if st[2] is None or low<st[2]:
                                st[2:] = [low,u+1]
        if not live:
            print("ALL EIGHT RAYS CERTIFIED; max row",last,flush=True)
            return
        if u%1000==0:
            print("prefix through u",u,"seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>265:
            print("PARTIAL through u",u,"live",sorted(live),"stats",stats,flush=True)
            return

scan()
```
