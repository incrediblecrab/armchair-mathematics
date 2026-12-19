```python
import itertools as it
import sympy as s

Q = s.Rational
t,u = s.symbols('t u')
b = Q(1,4)
r = 8-4*t
V = [(-9,7),(-6+3*t/11,-7*t/11),(-3*t/13,-3-5*t/13),(6,7)]
N = [(-7,-3),(-1,-2),(5,-3),(0,1)]
heights = [-14-7*u/3,-(6+t+u)/2,(5*u-9)/3,s.Integer(7)]
sides = []
events = {}

def register(f,source):
    f = s.factor(f)
    assert f != 0, source
    for g,_ in s.factor_list(f)[1]:
        g = s.Poly(g,t).monic()
        if g.degree() and g.count_roots(0,b):
            events.setdefault(g,[]).append(source)

for e,v in enumerate(heights):
    i,j = (e,(e+1)%4) if e!=3 else (0,3)
    lo,hi = V[i][0],V[j][0]
    ax,ay = N[e]
    tests = [('lo',u-lo),('hi',u-hi),('u',u),('v',v),('N',ax*u+ay*r*v)]
    tests += [('H'+str(k),(r-1)*u*v-r*h*v+u*g) for k,(h,g) in enumerate(V)]
    factors = {}
    for lab,f in tests:
        c,fs = s.factor_list(f)
        assert c
        for g,_ in fs:
            if not g.has(u):
                register(g,(e,lab,'content'))
            else:
                g = s.Poly(g,t,u,domain=s.QQ).monic().as_expr()
                factors.setdefault(g,[]).append(lab)
    for g,l in factors.items():
        register(s.Poly(g,u).LC(),(e,l,'leading'))
        register(s.discriminant(g,u),(e,l,'discriminant'))
    for (g,l),(h,m) in it.combinations(factors.items(),2):
        register(s.resultant(g,h,u),(e,l,m))
    sides.append((lo,hi,factors))

print('All event polynomials with a zero on [0,1/4], before segment filtering:')
for g,sources in events.items():
    print(g.as_expr(),g.intervals(eps=Q(1,10**9),inf=0,sup=b),
          'sources:',sources,flush=True)

def contacts_at(a):
    total = 0
    for e,(lo,hi,fs) in enumerate(sides):
        lo,hi = [s.sympify(x).subs(t,a) for x in (lo,hi)]
        contacts = {}
        for f,l in fs.items():
            p = s.Poly(f.subs(t,a),u)
            if p.is_zero:
                continue
            for w in p.real_roots():
                if lo <= w <= hi:
                    contacts.setdefault(w,[]).extend(l)
        total += len(contacts)
        print(' E',e,[(str(w),'/'.join(sorted(set(l)))) for w,l in
                       sorted(contacts.items(),key=lambda z:z[0])])
    print(' unique sites:',total-4)

for a in [Q(0),Q(1,8),b]:
    print('t =',a)
    contacts_at(a)
```
