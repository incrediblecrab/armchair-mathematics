```python
from math import comb
from fractions import Fraction

# N=m+n. Seek just 28 certificate cubics indexed by (a,j), weighted by
# binom(N-7,a) binom(n,j) (p-2)^j. Mark j individual legs whose p-2 is used.
def boxadd(out, poly, width, scale):
    for i, t in enumerate(poly):
        for h in range(width):
            out[i+h] += scale*t

B, T, H = [], {}, {}
for k in range(7):
    b = [0]*(k+1)
    if k == 0:
        b[0] = 1
    for s in range(k):
        boxadd(b, B[s], k-s+1, -comb(k,s))
    B.append(b)
    for j in range(k+1):
        h = [0]*7
        boxadd(h, b, 7-k, 2**(k-j))
        if 1 <= k <= 5:
            t = [0]*(k+2)
            for s in range(j,k+1):
                count = comb(k-j,s-j)
                boxadd(t, B[s], k-s+2, -count*2**(s-j))
                if 1 <= s < k:
                    boxadd(t, T[s,j], k-s+1, -count)
            T[k,j] = t
            boxadd(h, t, 6-k, 1)
        H[k,j] = h

def tog(h):
    assert h == h[::-1]
    a = h[0]
    b = h[1]-6*a
    c = h[2]-15*a-4*b
    return (a,b,c,h[3]-20*a-6*b-2*c)

C = {}
for j in range(7):
    for a in range(7-j):
        C[a,j] = tog([sum(comb(7-j,k-j-a)*H[k,j][l]
                          for k in range(j+a,7)) for l in range(7)])

def gamma(m,n,p):
    return tuple(sum(comb(m+n-7,a)*comb(n,j)*(p-2)**j*g[l]
                     for (a,j),g in C.items()) for l in range(4))

# Independent evaluation from the original kernel: M=Z^{-1},
# K_st=(-1)^d sum_w M_sw x^(rw-rs) Z_wt, H*=-bar(K)^(-1).
def direct(m,n,p,x):
    states = sorted((i+j+b,b,i,j)
                    for b in (0,1) for i in range(min(m,6)+1)
                    for j in range(min(n,6)+1)
                    if i+j+b < 7 and (not b or i+j))
    states.append((7,2,0,0))
    N = len(states)
    Z = [[0]*N for _ in states]
    for s,(rs,b,i,j) in enumerate(states):
        for t in range(s,N):
            rt,c,u,v = states[t]
            if c==2:
                Z[s][t]=1
            elif c>=b and u>=i and v>=j:
                Z[s][t]=comb(m-i,u-i)*comb(n-j,v-j)
                if c==0:
                    Z[s][t]*=2**(u-i)*p**(v-j)
    M = [[0]*N for _ in states]
    result = [0]*N
    result[-1]=1
    for s in reversed(range(N)):
        M[s][s]=1
        rs = states[s][0]
        for t in range(s+1,N):
            M[s][t]=-sum(M[s][w]*Z[w][t] for w in range(s,t))
            d=states[t][0]-rs
            if d==0:
                assert Z[s][t] == M[s][t] == 0
                continue
            K=(-1)**d * sum(M[s][w]*x**(states[w][0]-rs)*Z[w][t]
                            for w in range(s,t+1))
            q,r=divmod(K,x-1)
            assert not r
            result[s]+=q*result[t]
    return result[0]

for args in ((1,6,3),(3,4,19),(6,1,7),(8,9,121)):
    g=gamma(*args)
    for x in (0,-1,-2,2,3,4,5):
        assert direct(*args,x)==sum(z*x**l*(1+x)**(6-2*l)
                                    for l,z in enumerate(g))
    print("seven exact direct kernel checks:", args, g)

def evalneg(g,f):
    u,v=f.numerator,f.denominator
    return sum(z*(-u)**l*v**(3-l) for l,z in enumerate(g))

fs=sorted({Fraction(i,j) for i in range(1,65) for j in range(1,65)},
          key=lambda f:(f.numerator+f.denominator,f.denominator))
pos=[f for f in fs if min(evalneg(g,f) for g in C.values())>0]
neg=[f for f in fs if max(evalneg(g,f) for g in C.values())<0]
pairs=[(u,v) for u in neg for v in pos if u<v]
print("Common strict separators, small-height ordered pair:", pairs[:1])
if pairs:
    u,v=pairs[0]
    for name,i in (("constant",lambda g:g[0]),
                   ("minus scaled G(-u)",lambda g:-evalneg(g,u)),
                   ("scaled G(-v)",lambda g:evalneg(g,v)),
                   ("leading",lambda g:g[3])):
        print(name,"minimum and maximum over 28:",min(map(i,C.values())),max(map(i,C.values())))
    for j in range(7):
        print("j=",j,"cubics (constant first), a=0,...,6-j:",
              [C[a,j] for a in range(7-j)])
```
