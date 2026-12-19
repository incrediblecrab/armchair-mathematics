```python
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd

# The eight unresolved base boxes form the cube [-1,1]^3 in these coordinates:
# u=38*w1-17, v=38*w2-11, t=6*(h-1).
# Affines are (u coefficient, v coefficient, t coefficient, constant).
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(s,a): return tuple(s*x for x in a)
def sub(a,b): return add(a,mul(-1,b))
def val(a,v): return a[3]+sum(x*y for x,y in zip(a[:3],v))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm(a):
    g=gcd(*a)
    return tuple(x//g for x in a) if g else a

# Use actual primal/dual vectors: their minima give upper bounds everywhere
# in the cube, even if some omitted vector is shorter.
Pidx=[(0,0,1),(-1,0,1),(0,-1,1),(-1,0,2),(-1,-1,2),(-1,-1,3),(-2,-1,4)]
Qidx=[(0,1,0),(1,2,1),(2,1,1)]
forms=[]
for c,d,k in Pidx:
    X=(7*k,3*k,0,38*(4*k+7*c+3*d))
    Y=(-k,5*k,0,38*(k-c+5*d))
    forms.append(((0,0,38*k,228*k),[X,Y]))  # 228 times primal length
for a,b,m in Qidx:
    A=abs(5*a+b)+abs(7*b-3*a)
    S=(a,b,0,17*a+11*b-38*m)
    forms.append(((0,0,A,6*A),[S]))          # 228*h times dual length
uncertain=sorted({s for _,terms in forms for s in terms if abs(s[3])<sum(map(abs,s[:3]))})
cube=[tuple(sign if i==axis else 0 for i in range(3))+(1,)
      for axis in range(3) for sign in (-1,1)]
print("Sign planes:",uncertain,flush=True)

def vertices(ineq):
    # Enumerate feasible intersections of triples by integer Cramer's rule.
    planes=list(dict.fromkeys(norm(a) for a in ineq if any(a[:3])))
    if any(not any(a[:3]) and a[3]<0 for a in ineq): return []
    out=set()
    for a,b,c in combinations(planes,3):
        bc=cross(b,c)
        den=dot(a[:3],bc)
        if not den: continue
        ca,ab=cross(c,a),cross(a,b)
        num=tuple(-a[3]*i-b[3]*j-c[3]*k for i,j,k in zip(bc,ca,ab))
        if den<0: den,num=-den,tuple(-x for x in num)
        if all(dot(n[:3],num)+n[3]*den>=0 for n in planes):
            out.add(tuple(F(x,den) for x in num))
    return sorted(out)

def params(v):
    u,y,t=v
    return ((17+u)/38,(11+y)/38,1+t/6)

# On a polytope where p,q are affine, f=p*q-3*228^2*h has its
# maximum on an edge or vertex: on any face of dimension >=2 take
# a nonzero tangent direction keeping p fixed. Along it f is affine.
# Testing all pairs of vertices includes every edge (also degenerate cells).
best=None
bestpts=set()
def observe(score,v):
    global best,bestpts
    if best is None or score>best: best,bestpts=score,{v}
    elif score==best: bestpts.add(v)

count=verts=segments=critical=0
for signs in product((-1,1),repeat=len(uncertain)):
    chosen=dict(zip(uncertain,signs))
    base=cube+[mul(s,a) for a,s in chosen.items()]
    aff=[]
    for lin,terms in forms:
        for a in terms:
            s=chosen.get(a,1 if a[3]>=0 else -1)
            lin=add(lin,mul(6*s,a))
        aff.append(lin)
    ps,qs=aff[:len(Pidx)],aff[len(Pidx):]
    for pi,p in enumerate(ps):
        for qi,q in enumerate(qs):
            V=vertices(base+[sub(r,p) for r in ps]+[sub(r,q) for r in qs])
            if not V: continue
            count+=1
            verts+=len(V)
            data=[]
            for v in V:
                pv,qv=val(p,v),val(q,v)
                fv=pv*qv-3*228**2*(1+v[2]/6)
                data.append((v,pv,qv,fv))
                observe(fv,v)
            for (v,p0,q0,f0),(w,p1,q1,f1) in combinations(data,2):
                segments+=1
                A=(p1-p0)*(q1-q0)
                B=f1-f0-A
                if A<0 and 0<B<-2*A:
                    critical+=1
                    s=-B/(2*A)
                    observe(f0+s*(B+A*s),tuple(x+s*(y-x) for x,y in zip(v,w)))
print("Nonempty cells, vertex incidences, segments, interior segment maxima:",
      count,verts,segments,critical)
print("Exact maximum of upper bound on P*Q-3h:",best/228**2)
print("Maximizing points seen (w1,w2,h), first 12 of",len(bestpts),":",
      [tuple(map(str,params(v))) for v in sorted(bestpts)[:12]])

if best>0:
    # Decide whether a maximizer of the local upper bound is an actual witness.
    for v in sorted(bestpts):
        x,y,h=params(v)
        P=F(8)
        Q=F(1)
        for k in range(1,17):
            u,vv=k*x-round(k*x),k*y-round(k*y)
            for e,f in product((-1,0,1),repeat=2):
                i,j=u+e,vv+f
                P=min(P,k*h+abs(7*i+3*j)+abs(5*j-i))
        for a,b in product(range(15),range(-10,11)):
            if a==0 and b<=0: continue
            S=a*x+b*y
            Q=min(Q,h*F(abs(5*a+b)+abs(7*b-3*a),38)+abs(S-round(S)))
        print("Full systoles and product at",params(v),":",P,Q/h,P*Q/h)
        if P*Q>3*h: break
```
