```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb

S = ("03","36","06","02","35","68")
D = ("15","17","18","24","25","57")
G = (1,2,3,1,2,3)
U = tuple(256**i for i in reversed(range(6)))
bias = 128*sum(U)

def coord(e,i):
    return ((e+bias)//U[i])%256-128

def unpack(e):
    return tuple(coord(e,i) for i in range(6))

def mul(f,g):
    h = defaultdict(int)
    for d,w in g.items():
        for e,v in f.items():
            h[e+d] += w*v
    return dict(h)

def factors(seed):
    chords = [tuple(map(int,s)) for s in seed]
    @cache
    def p(i,j):
        if j==i+1 or (i,j)==(0,8): return {0:1}
        if (i,j) in chords: return {U[chords.index((i,j))]:1}
        for t,(k,l) in enumerate(chords):
            if k<i<l<j or i<k<j<l:
                a,b,c,d = sorted((i,j,k,l))
                h = defaultdict(int)
                for f in (mul(p(a,b),p(c,d)),mul(p(a,d),p(b,c))):
                    for e,v in f.items(): h[e-U[t]] += v
                return dict(h)
        raise ValueError((i,j))
    return [p(*map(int,s)) for s in D]

def flip(f,i):
    P,d = {2:(U[1],U[0]+U[5]-U[1]),3:(0,U[0]),4:(0,U[1])}[i]
    layers = defaultdict(dict)
    for e,w in f.items(): layers[coord(e,i)][e] = w
    result = {}
    for k,H in layers.items():
        for _ in range(max(0,-k)):
            Q = {}
            for e in sorted(H):
                v = H[e]-Q.get(e-d,0)
                assert v>=0 and (not v or e+d in H)
                if v: Q[e] = v
            H=Q
        if k>0: H=mul(H,{t*d:comb(k,t) for t in range(k+1)})
        result.update((e+k*(P-2*U[i]),v) for e,v in H.items())
    return result

old=factors(S)
newC=factors(("03","36","38","02","35","68"))
newXC=factors(("03","36","38","13","35","68"))
newXY=factors(("03","36","06","13","46","68"))

# Compute entire extreme c-layers of the POWERED product, without specializing z.
def outer3(F,P,sign):
    h=[{0:1},{},{}]
    for f,n in sorted(zip(F,P),key=lambda fn:len(fn[0])):
        lo=min(sign*coord(e,2) for e in f)
        parts=[{e:v for e,v in f.items() if sign*coord(e,2)==lo+i} for i in range(3)]
        for _ in range(n):
            hh=[defaultdict(int) for _ in range(3)]
            for i in range(3):
                for j in range(3-i):
                    for e,v in mul(h[i],parts[j]).items(): hh[i+j][e]+=v
            h=hh
    return {e:v for layer in h for e,v in layer.items()}

for m in (1,2,3):
    P=tuple(m*t for t in G)
    raw=outer3(old,P,1)
    H=flip(raw,2)
    for name,F,T in (("c",newC,H),("xc",newXC,flip(H,3))):
        assert T==outer3(F,P,-1)
        n=0
        best=None
        for e,L in T.items():
            R=T.get(e+2*U[2],0)
            if R:
                M=T.get(e+U[2],0)
                n+=1
                candidate=(Fraction(M*M,L*R),unpack(e+U[2]),(L,M,R))
                if best is None or candidate<best: best=candidate
        print("top three 38-layers",name,m,"exponents",sorted({coord(e,2) for e in T}),
              "old terms",len(raw),"new terms",len(T),"38 triples",n,"min",best,flush=True)

# The global closest xy example lies at simultaneous minima of the NEW x,y
# exponents. Extract the complete joint layer, not a row with z specialized.
def xy_face(F,P,sign):
    h={0:1}
    for f,n in zip(F,P):
        lx=min(sign*coord(e,3) for e in f)
        ly=min(sign*coord(e,4) for e in f)
        g={e:v for e,v in f.items() if sign*coord(e,3)==lx and sign*coord(e,4)==ly}
        assert g
        for _ in range(n): h=mul(h,g)
    return h

for N in (1,2,3):
    results=[]
    for r in range(3):
        for s in range(3):
            A,B,C,Dd,E,F= N,2*N+r,3*N,N+s,2*N+s,3*N+r
            P=(A,B,C,Dd,E,F)
            K=A+E+F
            layer=xy_face(old,P,-1)
            assert all(coord(e,3)==Dd+E and coord(e,4)==K for e in layer)
            turned=flip(flip(layer,3),4)
            assert turned==xy_face(newXY,P,1)
            a=-(A+B+C+Dd+E)
            c=-(B+C)
            z=-B
            row={coord(e,1):v for e,v in turned.items()
                 if coord(e,0)==a and coord(e,2)==c and coord(e,5)==z}
            shift=B+C-F
            assert row=={shift+t:comb(K,t) for t in range(K+1)}
            t=K//2
            triple=tuple(row[shift+t+d] for d in (-1,0,1))
            L,M,R=triple
            results.append((r,s,K,str(Fraction(M*M,L*R))))
            if N==3 and r==2 and s==2:
                print("full closest row","seed",("03","36","06","13","46","68"),"powers",P,
                      "center",(a,shift+t,c,-Dd-E,-K,z),"triple",triple,
                      "det",M*M-L*R,"old layer terms",len(layer),
                      "new layer terms",len(turned),flush=True)
    print("xy binomial face",N,"(r,s,width,ratio)",results,flush=True)
```
