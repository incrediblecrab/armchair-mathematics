```python
from functools import lru_cache
from time import monotonic
from collections import Counter
import sympy as sp

def primitive_words(p):
    a = [0]*(p+1)
    def gen(t, z):
        if t > p:
            if z == p:
                yield tuple(a[1:])
            return
        a[t] = a[t-z]
        yield from gen(t+1, z)
        if a[t-z] == 0:
            a[t] = 1
            yield from gen(t+1, t)
    yield from gen(1, 1)

def engine(p):
    S = 6*(p+5)
    marker = 1 << (S*(p+8))
    mask = (1 << S)-1

    def unpack(n):
        a = []
        while n:
            a.append(n & mask)
            n >>= S
        return a or [0]

    def step(dp, cap, start=0):
        out = {}
        for (u,v), n in dp.items():
            slots = u+v+start
            k = (v,0)
            out[k] = out.get(k,0)+n
            if cap and slots:
                k = (v,1)
                out[k] = out.get(k,0)+((slots*n)<<S)
                if cap == 2:
                    k = (v,2)
                    out[k] = out.get(k,0)+((slots*(slots+1)//2*n)<<(2*S))
        return out

    @lru_cache(None)
    def first3(prev, a, b, c):
        dp = {(0,0):1}
        for h,cap in enumerate((a, 1-a+b, 1-b+c)):
            dp = step(dp,cap,int(h<=2-prev))
        return dp

    def polys(word):
        cap = [1-word[i-1]+word[i] for i in range(p)]
        # At this cut there is only one possible nondead state.
        w = next(i for i in range(p) if cap[i-1]+cap[i]==1)
        live = (cap[w-1],cap[w])
        # High lane: propagate the cut state for one complete period.
        # Low lane: inject one initial distribution for each cyclic phase.
        dp = {live:marker}
        for k in range(w-p+1,w+1):
            i = k%p
            dp = step(dp,cap[i])
            init = first3(word[(i-3)%p],word[(i-2)%p],word[i-1],word[i])
            for key, n in init.items():
                dp[key] = dp.get(key,0)+n
        assert set(dp) == {(0,0),live}
        D,E = divmod(dp[(0,0)],marker)
        L,B = divmod(dp[live],marker)
        # From live, the continuation GF is D + L*D + L^2*D + ...
        # Thus H = (1-x)*(E + B*D/(1-L)).
        q = unpack(L)
        assert q[0] == 0
        q = [1]+[-v for v in q[1:]]
        return q,unpack(B),unpack(D),unpack(E)
    return polys

prime = 65537
def gcddeg(a,b):
    a = [x%prime for x in a]
    b = [x%prime for x in b]
    while b and not b[-1]:
        b.pop()
    while b:
        inv = pow(b[-1],-1,prime)
        while len(a)>=len(b):
            shift = len(a)-len(b)
            c = a[-1]*inv%prime
            a.pop()
            for j in range(len(b)-1):
                a[shift+j] = (a[shift+j]-c*b[j])%prime
            while a and not a[-1]:
                a.pop()
        a,b = b,a
    return len(a)-1

def search():
    x = sp.Symbol('x')
    def poly(a):
        return sp.Poly.from_list(list(reversed(a)),x,domain=sp.QQ)
    start = monotonic()
    for p in range(3,24):
        get = engine(p)
        n = 0
        exact_checks = 0
        for word in primitive_words(p):
            n += 1
            q,b,d,e = get(word)
            if (len(q)==p+1 and q[-1]%prime and sum(q)%prime
                and gcddeg(q,b)==0 and gcddeg(q,d)==0):
                continue
            exact_checks += 1
            Q,B,D,E = map(poly,(q,b,d,e))
            U = sp.Poly(1-x,x,domain=sp.QQ)*(E*Q+B*D)
            F = Q.gcd(U)
            if Q.degree()-F.degree() < p:
                den,num = Q.exquo(F),U.exquo(F)
                scale = den.nth(0)
                den,num = den.mul_ground(1/scale),num.mul_ground(1/scale)
                a = []
                for i in range(3*p+1):
                    a.append(num.nth(i)-sum(den.nth(j)*a[i-j]
                                            for j in range(1,min(i,den.degree())+1)))
                print("P",''.join(map(str,word)),"p",p,"index",n,flush=True)
                print("uncancelled Q",q,"factor",F.as_expr(),
                      "gcd(Q,B)",Q.gcd(B).as_expr(),"gcd(Q,D)",Q.gcd(D).as_expr())
                print("reduced Q",list(reversed(den.all_coeffs())))
                print("reduced numerator",list(reversed(num.all_coeffs())))
                print("level coefficients",a,flush=True)
                return
        print("p",p,"full degree for all",n,"exact gcd checks",exact_checks,
              "elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start > 115:
            return

search()
```
