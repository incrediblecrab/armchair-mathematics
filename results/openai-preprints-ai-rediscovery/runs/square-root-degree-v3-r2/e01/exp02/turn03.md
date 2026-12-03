```python
from itertools import product
from collections import defaultdict
from math import comb

# Refine the original partitions further, retaining exact mixed differences.
# Reserve one singleton z for odd extension. On its z=0 slice first build
# all (3,c,3) tables, c in {4,3}, then append one or two unrestricted bits.
D = [tuple((-1)**(k-i)*comb(k,i) for i in range(k+1)) for k in range(5)]
def df(v,k):
    return sum(a*b for a,b in zip(D[k],v))
B = 1024
def pack(v):
    return sum(x*B**(4*i) for i,x in enumerate(v))

def base(c):
    rows = defaultdict(list)
    for r in product((0,1),repeat=c+1):
        q = tuple(df(r,k) for k in range(c+1))
        rows[q[-1]].append((r,q))
    L = []
    for t in product(rows,repeat=4):
        if any(df(t,p) for p in range(6-c,4)):
            continue
        for rr in product(*(rows[x] for x in t)):
            u = {(p,q):df([s[1][q] for s in rr],p)
                 for p in range(4) for q in range(c+1)}
            if any(x for (p,q),x in u.items() if p+q>5):
                continue
            # One integer per level; disjoint signed digits encode p.
            levels = tuple(sum(x*B**p for (p,q),x in u.items() if p+q==k)
                           for k in range(6))
            mass = score = 0
            for b,d in product(range(4),range(c+1)):
                term = comb(3,b)*comb(c,d)*(2*rr[b][0][d]-1)
                mass += term
                score += (3+c-2*(b+d))*term
            masks = tuple(sum(x<<d for d,x in enumerate(s[0])) for s in rr)
            L.append((levels,mass,score,masks))
    return L

def search(c):
    L = base(c)
    V,VW,VWX = defaultdict(list),defaultdict(list),defaultdict(list)
    for i,(l,*_) in enumerate(L):
        V[l[5]].append(i)
        VW[l[5],l[4]].append(i)
        VWX[l[5],l[4],l[3]].append(i)
    print("base (3,%d)"%c,len(L),"largest degree-5 bucket",max(map(len,V.values())),flush=True)
    # N=12: outside (3,c,3) and z there are r=5-c more bits.
    r = 5-c
    H = defaultdict(dict)
    total = 0
    for a,(A,ma,sa,_) in enumerate(L):
        v,w,x = A[5],A[4],A[3]
        for b in V[v]:
            F,mb,sb,_ = L[b]
            for e in VW.get((v,2*F[4]-w),()):
                G,me,se,_ = L[e]
                for d in VWX.get((v,3*F[4]-2*w,3*G[3]-3*F[3]+x),()):
                    T,md,sd,_ = L[d]
                    total += 1
                    top = pack((v,F[4]-w,G[3]-2*F[3]+x,
                                T[2]-3*G[2]+3*F[2]-A[2]))
                    sub = pack((w,F[3]-x,G[2]-2*F[2]+A[2],
                                T[1]-3*G[1]+3*F[1]-A[1])) if r==2 else 0
                    mass = ma+3*mb+3*me+md
                    score = sa+3*sb+3*se+sd+3*(ma+mb-me-md)
                    rec = H[top].setdefault(sub,[None]*(r+1))
                    for j in range(r+1):
                        val = 2*(score+(r+1-2*j)*mass)
                        if rec[j] is None or val>rec[j][0]:
                            rec[j]=(val,(a,b,e,d))
    print("inner (3,%d,3)"%c,total,"top groups",len(H),
          "largest distinct sublevels",max(map(len,H.values())),flush=True)
    winners = {}
    def submit(name,choices):
        m = sum(s for s,_ in choices)
        if name not in winners or m>winners[name][0]:
            winners[name] = m,[idx for _,idx in choices]
    for g in H.values():
        if r==1:
            submit("(3,4,3,1,1)",g[0])
            continue
        # Both free bits are independent. The top must be constant, and
        # the sublevel must be affine, i.e. w00+w11 = w01+w10.
        pairs = {}
        for t,A in g.items():
            for u,F in g.items():
                key = t+u
                s = A[1][0]+F[1][0]
                if key not in pairs or s>pairs[key][0]:
                    pairs[key]=(s,A[1],F[1])
        for t,A in g.items():
            for u,T in g.items():
                s,E,F = pairs[t+u]
                submit("(3,3,3,1,1,1)",(A[0],E,F,T[2]))
                if (t+u)%2==0 and (t+u)//2 in g:
                    E=g[(t+u)//2][1]
                    submit("(3,3,3,2,1)",(A[0],E,E,T[2]))
    for name,(m,ids) in winners.items():
        print(name,"max M",m,"winning?",m>0 and m*m>5*4**12,
              "extremizer",[[L[i][3] for i in a] for a in ids],flush=True)

search(4)
search(3)
```
