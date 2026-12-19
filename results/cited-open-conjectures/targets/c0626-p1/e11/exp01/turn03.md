```python
from collections import Counter
from functools import lru_cache
from time import monotonic

# All numbers of projected directions at once, with arbitrary pair-only
# points/directions. First keep just the relation forced by total T.
# This gives an upper-rank lift, not a rank-six exclusion for its misses.
# In each nonvertical direction the support is one point (I), two
# opposite projections (D), or two identical projections (S).
# For D the two tags must be opposite, by the marked + and - points.
# Local tags after subtracting signed midpoint: I,D: zero; S: +1,-1.
# For signed total c_i in direction i, test the occupancy sectors
# d_i=0 and d_i=-c_i. The sector d_i=c_i complements d_i=0.
# In the second sector the midpoint contribution equals the total of
# all offset tags, since T has total zero. No midpoint search is needed.

start=monotonic()
ring=(1<<96)-1
one=(1,1)
def conv(x,y):
    # y is a list of shifts for (length,tag), encoded length + 32*tag.
    z=0
    for v in y: z |= x<<v
    return (z&ring)|(z>>96)

@lru_cache(None)
def loc(kind,A,B):
    opposite=(kind=="D")
    sa,sb=(1,-1) if kind in ("S","V") else (0,0)
    da,db=(0,0) if kind=="V" else (1,-1 if opposite else 1)
    c=(da*A+db*B)%3
    t=(sa*A+sb*B)%3
    F=set(); H=set()
    for i in range(A+1):
        for j in range(B+1):
            d=(da*i+db*j)%3
            a=sa*i+sb*j
            if d==0: F.add(i+j+32*(a%3))
            if (d+c)%3==0: H.add(i+j+32*((a+t)%3))
    return (tuple(sorted(F)),tuple(sorted(H)),int(bool(c)),t)

def extend(P,F):
    return conv(P[0],F[0]),conv(P[1],F[1])

@lru_cache(None)
def target_mask(bits):
    out=0
    for tag in range(3):
        for j in range(16):
            if bits>>(32*tag+j)&1:
                out |= 1<<(32*((-tag)%3)+15-j)
    return out

# Free (no pair cost) directions and the vertical line are finishers.
# tags on the single support point of an I direction have no offset.
@lru_cache(None)
def finishes(odds,remaining):
    out=[]
    for m in range(remaining+1):
        V=loc("V",1+2*m,1+2*(remaining-m))
        root=extend(one,V)
        for single in range(odds+1):
            if (odds-single)%2: continue
            both=(odds-single)//2
            for same in range(both+1):
                P=root; H=0; t=V[3]
                for kind,num in (("I",single),("D",both-same),("S",same)):
                    f=loc(kind,1,int(kind!="I"))
                    H+=f[2]*num
                    t+=f[3]*num
                    for _ in range(num): P=extend(P,f)
                out.append((single+both,H,t%3,target_mask(P[0]),
                            target_mask(P[1]),m,remaining-m,single,both-same,same))
    return tuple(out)

types=[]
for A in range(1,16):
    for B in range(16):
        w=A//2+B//2
        if not 1<=w<=7: continue
        for kind in (("I",) if B==0 else (("D","S") if A>=B else ("S",))):
            # For D reversing a direction exchanges its two weights.
            # For S this is not a local symmetry, so keep both orders.
            types.append((w,A%2+B%2,kind,A,B,loc(kind,A,B)))
types.sort()

byW=Counter(); byR=Counter(); tight=Counter(); nnode=0
first={}
def walk(i,w,k,dirs,wdirs,h,t,P,used):
    global nnode
    nnode+=1
    for r,hf,tf,f,g,m,n,si,du,sa in finishes(14-k,7-w):
        support=h+hf
        if support in (1,2) or (support==0 and (t+tf)%3): continue
        # A forced 3-support relation might give a noncap: deliberately
        # retain those profiles as a relaxation in this first screen.
        hit0=bool(P[0]&f); hitH=bool(P[1]&g)
        status=2*hit0+hitH
        R=dirs+r; Wd=wdirs+r
        byW[Wd,status]+=1
        byR[R,status]+=1
        if Wd==8: tight[R,status]+=1
        if not status and Wd not in first:
            first[Wd]=(used,("V",1+2*m,1+2*n),("free I,D,S",si,du,sa),R,support)
    for j in range(i,len(types)):
        v,b,kind,A,B,F=types[j]
        if w+v>7: break
        if k+b>14: continue
        walk(j,w+v,k+b,dirs+1,wdirs+int(b>0),h+F[2],(t+F[3])%3,
             extend(P,F),used+((kind,A,B),))

walk(0,0,0,0,0,0,0,one,())
def tab(C):
    return [(v,)+tuple(C[v,i] for i in range(4)) for v in sorted({v for v,s in C})]
print("paid prefixes",nnode,"seconds",round(monotonic()-start,2))
print("cols: direction count, miss, centered-sector only, zero-sector only, both")
print("by W directions",tab(byW))
print("by all directions",tab(byR))
print("by all directions conditional on eight W directions",tab(tight))
print("first forced-relation misses (NOT candidate lifts)",first)
```
