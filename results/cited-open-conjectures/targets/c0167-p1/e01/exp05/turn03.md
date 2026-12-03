```python
import sympy as S

# Short coefficient certificates for H = sum_edges 2/(d+e) <= R.
# A root clique K_d has baseline H=d/2. If its vertices have excess
# line degrees e_i over d-1, its loss is at most sum_i e_i/(2*d-2+e_i):
# split the numerator of each edge loss and drop the other excess in
# each denominator. Verify the elementary edge inequality exactly.
l, u, v = S.symbols("l u v", positive=True)
loss_slack = u/(2*l+u) + v/(2*l+v) - (u+v)/(2*l+u+v)
print("edge loss bound, numerator:", S.factor(S.together(loss_slack).as_numer_denom()[0]))

h, r = S.symbols("h r", positive=True)
# At a hub, excess is r+1 on t vertices. Per spoke, the r edges to
# connector leaves recover at least the hub's loss per spoke.
s1 = 2*r/(h+2*r+1) - (r+1)/(2*h+r-1)
# Use just two connector cliques. At each, the spoke toward this hub
# has excess h-1. The hub clique's own H covers both such losses.
s2 = h*(h-1)/(2*(h+r)) - 2*(h-1)/(h+2*r+1)
i, j = S.symbols("i j", nonnegative=True)
for label, slack, den in [
    ("mean hubs", s1, (h+2*r+1)*(2*h+r-1)),
    ("two connectors", s2, 2*(h+r)*(h+2*r+1)/(h-1))
]:
    print(label, "cleared slack at h=3+i,r=1+j:",
          S.expand(S.cancel(slack*den).subs({h:3+i, r:1+j})))

# Check limiting gaps on the two closest observed unequal-hub slices.
x = S.symbols("x")
def polys(h,k,t,r):
    f = x*x-(h+1)*x+t
    F = x*x-(k+1)*x+t
    g = x*x-(r+3)*x+2
    return f,F,g,S.expand(f*F*g-t*(x-1)**2*(f+F))

f,F,g,P = polys(h,h+1,2,1)
print("near-balanced at x=h+1: f,F,g,sextic =",
      [S.factor(p.subs(x,h+1)) for p in (f,F,g,P)])
# g>0 and sextic<0 imply precisely one eigenvalue above h+1.
# Deleting connectors gives q2 >= the larger root of f.
alpha = (h+1+S.sqrt((h+1)**2-8))/2
print("lower squeeze for q2-(h+1):", S.limit(alpha-h-1,h,S.oo))

def randic(h,k,t,r):
    def hub(d):
        a = d-t
        return (a*(a-1)/(2*(d-1)) + a*t/S.sqrt((d-1)*(d+r))
                + t*(t-1)/(2*(d+r)))
    return (hub(h)+hub(k)+t/S.sqrt((h+r)*(k+r))
            +sum(t*r/S.sqrt((r+1)*(d+r)) for d in (h,k))
            + t*r*(r-1)/(2*(r+1)))

print("near-balanced limit R+1-(h+1):",
      S.limit(randic(h,h+1,S.Integer(2),S.Integer(1))-h,h,S.oo))
# For h=3,k=4,t=2 and r>=3, the larger root beta of g is >r+2.
# There f+F>0, g=0, so u1+u2=0 admits no negative direction.
# beta occurs in the connector contrast, and the Perron root exceeds it.
beta = (r+3+S.sqrt((r+3)**2-8))/2
print("connector-dominated exact limiting gap:",
      S.limit(randic(S.Integer(3),S.Integer(4),S.Integer(2),r)+1-beta,r,S.oo))
```
