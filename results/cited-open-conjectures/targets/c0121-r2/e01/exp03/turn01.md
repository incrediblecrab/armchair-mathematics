```python
from math import comb, gcd

# S(q) = [X^u Y^v Z^q] (1+Z+XZ)^A (1+X+XY)^B (1+Y+YZ)^C.
# Pack each Z-row into an integer; every digit is <= 3^(A+B+C).
N = 12
w = (3**(3*N)).bit_length()
Z = 1 << w
mask = Z - 1
rows = triples = gaps = weaker_newton = 0
best = newton_best = None

def minimum(old, num, den, data):
    if old is None or num * old[1] < old[0] * den:
        g = gcd(num, den)
        return num//g, den//g, data
    return old

def run():
    global rows, triples, gaps, weaker_newton, best, newton_best
    for A in range(N+1):
        ab = {(i,0): comb(A,i) * (1+Z)**(A-i) << (w*i)
              for i in range(A+1)}
        for B in range(N+1):
            abc = ab
            for C in range(N+1):
                for (u,v), s in abc.items():
                    rows += 1
                    lo = ((s & -s).bit_length()-1)//w
                    t = s >> (w*lo)
                    a = []
                    while t:
                        a.append(t & mask)
                        t >>= w
                    if 0 in a:
                        gaps += 1
                        print("GAP", (A,B,C,u,v), lo, a)
                    d = len(a)-1
                    for k in range(1,d):
                        l,m,r = a[k-1:k+2]
                        triples += 1
                        if m*m < l*r:
                            h = lo+k
                            L = max(1,(max(u,v)+1)//2)
                            while (L+1)**4*m*m >= L**4*l*r:
                                L *= 2
                            print("DEFECT (A,B,C,u,v,h,L)", (A,B,C,u,v,h,L),
                                  "S triple", (l,m,r), "row", (lo,a))
                            return
                        if l*r:
                            data = (A,B,C,u,v,lo+k,l,m,r,lo,d)
                            best = minimum(best, m*m, l*r, data)
                            num = m*m*k*(d-k)
                            den = l*r*(k+1)*(d-k+1)
                            weaker_newton += num < den
                            newton_best = minimum(newton_best, num, den, data)
                if C < N:
                    nxt = abc.copy()
                    for (u,v), s in abc.items():
                        key = (u,v+1)
                        nxt[key] = nxt.get(key,0) + s*(1+Z)
                    abc = nxt
            if B < N:
                nxt = ab.copy()
                for (u,v), s in ab.items():
                    for key in ((u+1,v),(u+1,v+1)):
                        nxt[key] = nxt.get(key,0) + s
                ab = nxt
    print("exhausted", (0,N), "nonempty rows", rows, "interior triples", triples,
          "gapped rows", gaps, "Newton violations", weaker_newton)
    print("smallest LC ratio, smallest support-normalized Newton ratio", best, newton_best)

run()
```
