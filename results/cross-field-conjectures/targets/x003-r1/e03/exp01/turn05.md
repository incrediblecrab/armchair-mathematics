```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F

# Diagnose a possible obstruction to the subdivision tree: does an equality
# point admit any ONE hull leaf valid on a full neighborhood? At equality
# x=P*sigma/3 and y=Q*sigma/3 (dual scaled by det), for a body diagonal
# sigma. EVERY participating vector is shortest, even one of weight zero:
# it pairs to det with the opposing convex combination, and is in the
# orthant of that combination. Thus exhaustive minima give a finite audit
# without assuming a bound of 13 on the labels used by the checker.
#
# Generate equality test points in the remaining packing window, with
# primitive (d,d,d). In coordinates (x,y-x,z-x) the columns below are
# (d,0,0),(s,h,0),(t,k,l); these HNFs cover this particular test family.
# This is a leaf test, not a purported root cover of all real lattices.
def ceil(a,b): return -((-a)//b)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def det2(a,b): return a[0]*b[1]-a[1]*b[0]
def neg(v): return tuple(-x for x in v)
def cross(u,v):
    return tuple(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3))

def contacts(d,h,l,k,s,t):
    P=3*d; Q=h*l; D=d*Q
    A=[]; C=[]
    # |y-x|<=P and |z-x|<=P for every primal point under consideration.
    for j in range(ceil(-P,l),P//l+1):
        zj=l*j
        for i in range(ceil(-P-k*j,h),(P-k*j)//h+1):
            yi=h*i+k*j
            if max(yi,zj,0)-min(yi,zj,0)>P: continue
            x0=s*i+t*j
            for u in range(ceil(-P-min(0,yi,zj)-x0,d),(P-max(0,yi,zj)-x0)//d+1):
                x=x0+d*u
                p=(x,x+yi,x+zj)
                n=abs(p[0])+abs(p[1])+abs(p[2])
                if 0<n<P: return None
                if n==P: A.append(p)
    # For C=D*B^-T, x+y+z=q*Q. Inside the l1 ball of radius Q only
    # q=0,+-1 occur; use central symmetry to omit q=-1 in the loop.
    for q in (0,1):
        for u in range(ceil(s*q-h,d),(s*q+h)//d+1):
            e=d*u-s*q
            y=l*e
            z0=-t*h*q-k*e
            for v in range(ceil(-Q-z0,d*h),(Q-z0)//(d*h)+1):
                z=z0+d*h*v
                w=(Q*q-y-z,y,z)
                n=abs(w[0])+abs(y)+abs(z)
                if 0<n<Q: return None
                if n==Q:
                    C.append(w)
                    if q: C.append(neg(w))
    if not C: return None
    assert (d,d,d) in A and P*Q==3*D
    return tuple(sorted(A)),tuple(sorted(C))

def inside(offsets,strict):
    v=[x for x in offsets if x!=(0,0)]
    if not strict and len(v)<len(offsets): return True
    if not v: return False
    if strict:
        # Handles a quadrilateral whose center is on both diagonals; strictly
        # positive weights on just three vertices are NOT required.
        return all(min(det2(x,y) for y in v)<0<max(det2(x,y) for y in v) for x in v)
    for x,y in combinations(v,2):
        if det2(x,y)==0 and dot(x,y)<0: return True
    for a,b,c in combinations(v,3):
        q=(det2(a,b),det2(b,c),det2(c,a))
        if min(q)>0 or max(q)<0: return True
    return False

def segments(V,strict):
    for (u,p),(v,q) in combinations(V,2):
        if det2(p,q)==0 and (dot(p,q)<0 if strict else dot(p,q)<=0):
            yield u,v

SIG=[(1,i,j) for i,j in product((-1,1),repeat=2)]
def leaf_types(A,C,P,Q,D,strict):
    out=set()
    for sig in SIG:
        groups=[]
        for vecs,K in ((A,P),(C,Q)):
            g=[]
            for w in vecs:
                signed=tuple(x*y for x,y in zip(sig,w))
                if min(signed)<(1 if strict else 0): continue
                assert sum(signed)==K
                g.append((w,(3*signed[0]-K,3*signed[1]-K)))
            groups.append(g)
        for side in range(2):
            for u,p in groups[side]:
                if p!=(0,0): continue
                opp=[q for v,q in groups[1-side] if dot(u,v)==D]
                if inside(opp,strict): out.add(("point-face" if side==0 else "face-point",sig))
        for pp in segments(groups[0],strict):
            opp=[(v,q) for v,q in groups[1] if all(dot(u,v)==D for u in pp)]
            if next(segments(opp,strict),None) is not None: out.add(("edge-edge",sig))
    return out

def independent_check(B):
    C=tuple(cross(B[(j+1)%3],B[(j+2)%3]) for j in range(3))
    D=dot(B[0],C[0]); assert D>0
    assert [[dot(a,c) for c in C] for a in B]==[[D*int(i==j) for j in range(3)] for i in range(3)]
    def enum(M,N):
        U=min(sum(map(abs,v)) for v in M)
        lim=[U*max(map(abs,v))//D for v in N]
        best=U; result=set()
        rows=tuple(zip(*M))
        for z in product(*(range(-v,v+1) for v in lim)):
            if not any(z): continue
            p=tuple(dot(row,z) for row in rows)
            L=sum(map(abs,p))
            if L<best: best=L;result.clear()
            if L==best: result.add(p)
        return best,tuple(sorted(result)),lim
    return D,enum(B,C),enum(C,B)

tot=Counter(); example={}; by_d={}
for d in range(1,6):
    batch=Counter()
    for Q in range(ceil(19*d*d,4),108*d*d//19+1):
        for l in range(1,Q+1):
            if Q%l: continue
            h=Q//l
            for k,s,t in product(range(h),range(d),range(d)):
                batch["examined"]+=1
                res=contacts(d,h,l,k,s,t)
                if res is None: continue
                A,C=res; P=3*d;D=d*Q
                strong=leaf_types(A,C,P,Q,D,True)
                if strong: label="open-hull"
                else:
                    closed=leaf_types(A,C,P,Q,D,False)
                    label="boundary-only" if closed else "no-closed-hull"
                batch[label]+=1
                if label not in example:
                    B=((d,d,d),(s,s+h,s),(t,t+k,t+l))
                    E,(p,aa,bp),(q,cc,bq)=independent_check(B)
                    assert (E,p,q,aa,cc)==(D,P,Q,A,C)
                    example[label]=(B,D,P,Q,bp,bq,A,C,sorted(leaf_types(A,C,P,Q,D,False)),sorted(strong))
    by_d[d]=dict(batch)
    print("d =",d,dict(batch),flush=True)
    tot.update(batch)
    if "boundary-only" in example or "no-closed-hull" in example: break

print("Totals:",dict(tot))
for label,e in example.items():
    B,D,P,Q,bp,bq,A,C,closed,strong=e
    print(label,"B columns",B,"det,P,Q",D,P,Q,"product",F(P*Q,D),
          "exhaustive inverse bounds",bp,bq,"primal contacts",A,
          "scaled-dual contacts",C,"closed rules",closed,"open rules",strong)
print("A boundary-only point is not a counterexample. It flags a potential need for a non-box split; KZ and chart seams must still be checked before inferring an obstruction.")
```
