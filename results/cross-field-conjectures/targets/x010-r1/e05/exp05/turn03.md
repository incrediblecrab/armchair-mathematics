```python
import itertools as it
import sympy as s

Q = s.Rational
z,l,r,u = s.symbols('z l r u')
a,b = -Q(5,32),Q(5,28)
h = Q(7,8)+z/5
fl = 2*l*l+(2+h-3*z)*l-3*z
fr = r*r-(2+h+3*z/2)*r+3*z
A,B = -2*l*r/3, (1+l)*(2-r)
def variations(signs):
    signs = [q for q in signs if q]
    return sum(i!=j for i,j in zip(signs,signs[1:]))
for label,g in [('A<14/5',Q(14,5)-A),('B<2/5',Q(2,5)-B)]:
    N = s.Poly(s.resultant(fl,s.resultant(fr,g,r),l),z).clear_denoms()[1].primitive()[1]
    if N.LC()<0:
        N = -N
    st = N.sturm()
    signs = [[s.sign(f.eval(q)) for f in st] for q in (a,b)]
    print(label,'norm descending',N.all_coeffs(),'Sturm signs',signs,
          'variations',list(map(variations,signs)),
          'central slack',g.subs({l:-Q(23,16),r:Q(23,8)}))
    assert N.count_roots(a,b)==0
for point,f in [(-3,fl),(-1,fl),(2,fr),(6,fr)]:
    t = l if f==fl else r
    print('branch bracket',t,point,[f.subs({t:point,z:q}) for q in (a,b)])

HL=(a,Q(27,32)); H0=(s.Integer(0),Q(7,8)); HR=(b,Q(51,56))
V=[(-3,-2),(6,-2),HR,HL]
S=set(V)
for lo,hi,v in [(-3,6,s.Integer(-2)),(b,6,1-u/2),(a,b,Q(7,8)+u/5),(-3,a,1+u)]:
    for f in [u,v,3*v-u*v.diff(u)]+[2*u*v-3*j*v+u*k for j,k in V]:
        if s.expand(f)!=0:
            for q in s.Poly(f,u).real_roots():
                if lo<=q<=hi:
                    S.add((q,s.simplify(v.subs(u,q))))
S=sorted(S,key=lambda p:tuple(map(float,p)))
hinges=[(HL,(-1,-2)),(H0,(-1,-20)),(HR,(0,-1)),(H0,(-1,-2))]
certs=[
    (0,1,Q(7,4),-Q(2,5),Q(3,8),-Q(1,10),[0,0,0,0]),
    (Q(17473,52030),1,Q(9194,5203),-Q(7409,10406),Q(10061,31218),-Q(47327,104060),
     [Q(8304,26015),Q(360,5203),Q(16968,26015),0]),
    (Q(2525,5126),1,Q(4751,2563),-Q(6977,5126),Q(2188,7689),-Q(7651,10252),
     [Q(1200,2563),Q(1566,2563),Q(1050,2563),0]),
    (1,0,Q(23,8),-Q(15,8),Q(23,24),-Q(1,2),[0,0,0,Q(3,2)])]
def sign(q):
    return int(s.sign(s.expand(q)))
for w,t,C,cx,cy,om,bs in certs:
    U=[]
    gaps=[]
    for x,y in S:
        vx,vy=cx-om*y,cy+om*x
        for ((hx,hy),(dx,dy)),coef in zip(hinges,bs):
            if coef and sign(dx*(y-hy)-dy*(x-hx))>0:
                vx-=coef*(y-hy)
                vy+=coef*(x-hx)
        U.append((vx,vy))
        gaps.append(sign(C-w*x*x-t*y*y-x*vx-3*y*vy))
    work=[sign((S[i][0]-S[j][0])*(U[i][0]-U[j][0])+
               (S[i][1]-S[j][1])*(U[i][1]-U[j][1])) for i,j in it.combinations(range(len(S)),2)]
    print('facet',w,t,C,'strict slack sites',[i for i,g in enumerate(gaps) if g>0],
          'negative gaps',gaps.count(-1),'negative pair works',work.count(-1),
          'zero pair works',work.count(0),flush=True)
    assert min(gaps)>=0 and min(work)>=0
print("dictionary diagonal intersection",s.factor(certs[2][2]/(1+certs[2][0])))
```
