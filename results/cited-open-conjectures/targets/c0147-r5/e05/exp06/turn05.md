```python
from collections import Counter
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R,q,Z = ring("q,Z", ZZ)  # Z=q^(m-13)
def prod(xs):
    a=R.one
    for x in xs: a*=x
    return a
def br(e):
    assert e>=1
    return sum((q**i for i in range(e)),R.zero)

def match(ids):
    if not ids:
        yield (),1
        return
    for t in range(1,len(ids)):
        for ps,sg in match(ids[1:t]+ids[t+1:]):
            yield ((ids[0],ids[t]),)+ps,sg*(-1)**(t-1)

def data(m,ps):
    E=(m+10,m+5,m+2,m-3,1,0)
    pairs=[(E[u],E[v]) for u,v in ps]
    wt=[a+b-5 for a,b in pairs]
    return pairs,wt

# All inequalities here are affine in m; certify them on the entire ray.
def classify(xs,ys):
    if all(b>=a>=0 for a,b in zip(xs,ys)): return True
    assert any(b<=a<0 for a,b in zip(xs,ys)), (xs,ys)
    return False

def branching(top,bot):
    out=[]
    for j in range(len(bot)):
        for i in range(j+1):
            u=1+2*(j-i)
            out.extend([(u+top[i]-bot[j],1),(u+bot[i]-top[j+1],1),
                        (u+bot[i]-bot[j],-1),(u+top[i]-top[j+1],-1)])
    return out

def summand(m,ps,order,i,j):
    mu=(2*m-2,m+6,m-4)
    pairs,wt=data(m,ps)
    a,b,c=(wt[u]-(m-4) for u in order)
    assert i+j==c and sum(y for x,y in pairs)-3==m-5
    top=(m+2,10,0)
    bot=(m+2-i,10-j)
    assert sum(top)-sum(bot)==c and sum(bot)-a==b
    gaps=[top[0]-bot[0],bot[0]-top[1],top[1]-bot[1],bot[1],
          bot[0]-a,a-bot[1]]
    factors=[(x-y,1) for x,y in pairs]
    for v in range(3):
        for u in range(v):
            d=mu[u]-mu[v]+2*(v-u)
            factors.extend([(d-1,1),(d+1,-1)])
    # Divide F by q^(m-5) and by all c'_mu brackets EXCEPT these three.
    omitted=[(0,m-4),(1,m-4),(2,2)]  # (zero-based row, one-based column)
    om=[mu[r]-col+1+2*sum(w>=col for w in mu[r+1:]) for r,col in omitted]
    assert om==[m+7,13,m-5]
    factors.extend((e,1) for e in om)
    factors+=branching(top,bot)+branching(bot,(a,))
    return gaps,factors

terms=[]
surv=[]
for ps,sg in match(tuple(range(6))):
    def support(m):
        _,w=data(m,ps)
        return [v-(m-4) for v in w]+[(2*m-2)-v for v in w]
    if not classify(support(13),support(14)): continue
    w0=data(13,ps)[1]; w1=data(14,ps)[1]
    order=sorted(range(3),key=w0.__getitem__,reverse=True)
    assert classify([w0[u]-w0[v] for u,v in zip(order,order[1:])],
                    [w1[u]-w1[v] for u,v in zip(order,order[1:])])
    a,b,c=[w0[u]-9 for u in order]
    assert [w1[u]-10 for u in order]==[a+1,b,c]
    count=0
    for i in range(c+1):
        g,f=summand(13,ps,order,i,c-i)
        h,k=summand(14,ps,order,i,c-i)
        if not classify(g,h): continue
        count+=1
        ex=Counter()
        for (x,v),(y,w) in zip(f,k,strict=True):
            assert v==w and y>=x>=1
            ex[y-x,x]+=v
        # Multiply by (1-q)^4; retain variable numerators as 1-q^x Z^s.
        assert sum(v for (s,x),v in ex.items() if s)==4
        const=sg*R.one
        top=Counter(); bot=Counter()
        for (s,x),v in ex.items():
            if not v: continue
            if s:
                (top if v>0 else bot)[s,x]+=abs(v)
            elif x!=1:
                assert v>0
                const*=br(x)**v
        terms.append((const,top,bot))
    surv.append((sg,b,c,count))

common=Counter()
for _,_,bot in terms: common |= bot
def linear(fs):
    return prod((1-q**x*Z**s)**v for (s,x),v in fs.items())
N=sum((p*linear(top+common-bot) for p,top,bot in terms),R.zero).exquo(linear(common))
N=N.exquo(q**3)
assert max(j for i,j in N)==4
P=[sum((v*q**i for (i,k),v in N.items() if k==j),R.zero) for j in range(5)]
assert P[3]==q**30*P[1] and P[4]==q**60*P[0]
print("survivors (sign,b,c,branches)",surv,"total",len(terms))
for j in range(3):
    lo=min(i for i,k in P[j]); hi=max(i for i,k in P[j])
    row=[int(P[j].get((i,0),0)) for i in range(lo,hi+1)]
    assert row==row[::-1]
    print("P",j,"lowest exponent",lo,"span",hi-lo,
          "coefficients through midpoint",row[:(len(row)+1)//2])

rebuilt=R.zero
for j in range(5):
    B=sum((comb(4-i,j)*P[i] for i in range(5-j)),R.zero).exquo((1-q)**(4-j))
    deg=max(i for i,k in B)
    co=[int(B.get((i,0),0)) for i in range(deg+1)]
    assert min(co)>0
    rebuilt+=B*(1-q)**(4-j)*Z**(4-j)*(1-Z)**j
    print("B",j,"degree,min,max,B(1),endpoints",deg,min(co),max(co),sum(co),(co[0],co[-1]))
assert rebuilt==N
print("exact two-indeterminate identity verified")
```
