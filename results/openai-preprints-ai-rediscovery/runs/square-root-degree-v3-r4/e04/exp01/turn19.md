```python
# Continuous Gaussian-potential test for the one quadratic NPN class not
# covered by the bipartite-support argument: NAE3. No output-grid condition.
# V(p) = exp(-Phi^{-1}(p)^2/2). On [a,b] in (0,1/2], V >= 2a by concavity
# and -V'' = 2*pi/V <= pi/a. The interpolation error above the chord is
# at most pi*(b-a)^2/(8a). If b-a <= a/M, V is bounded by the chord
# times 1+1/(4M²), using pi<4. Independently round each input to adjacent
# knots; ceilings of this inflated nodal potential dominate V in expectation.
# Each partial is independent of its own input, so Jensen/triangle moves
# the bound from vertices to every real input, for each fixed weight vector.
from fractions import Fraction as F
from pathlib import Path
import tempfile, subprocess
from scipy.special import ndtri

L, M, scale = 12, 32, 10**9
D = (1 << (L+1))*M
knots = {0, D//2}
for k in range(2,L+2):
    a = D >> k
    knots.update(a+i*(a//M) for i in range(M+1))

def atan(d,n):
    return sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n+1))
pl = 16*atan(5,15)-4*atan(239,4)
pu = 16*atan(5,16)-4*atan(239,5)
c = F(2506628274631000,10**15)
e = c+F(1,10**15)
assert c*c < 2*pl < 2*pu < e*e and pu < 4

def taylor(x,n):
    term=F(1); E=F(1); A=x
    for j in range(1,n+1):
        term *= -x*x/(2*j)
        E += term
        A += x*term/(2*j+1)
    return E,A

def interval(t):
    if t==0: return 0,0
    if 2*t==D: return scale,scale
    p=F(t,D)
    z=round(-ndtri(float(p))*10**9)
    l,h=F(z-2,10**9),F(z+2,10**9)
    # Alternating Taylor bounds (also follow directly from the signed
    # remainder for exp(-u), so the early terms need not decrease).
    el,al=taylor(h,55)
    eu,au=taylor(l,54)
    assert au < (F(1,2)-p)*c and al > (F(1,2)-p)*e
    return (el*scale).__floor__(), (eu*scale).__ceil__()

data=[]
for t in sorted(knots):
    lo,hi=interval(t)
    upper=((4*M*M+1)*hi+4*M*M-1)//(4*M*M)
    data.append((t,lo,upper))

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using I=int64_t;
using B=__int128_t;
struct Node {I t,lo,up; int layer;};
struct Stats {I n=0,fail=0; int upper=0; array<I,3> ex{};};
int main(){
 int L,n;I D;
 if(scanf("%d%ld%d",&L,&D,&n)!=3)return 1;
 vector<Node>A,G;
 vector<I>pos;
 for(int k=0;k<n;k++){
   I t,l,u;if(scanf("%ld%ld%ld",&t,&l,&u)!=3)return 2;
   int h=2;while(h<L && t<(D>>h))h++;
   A.push_back({t,l,u,h});pos.push_back(t*D);
   if(t>=(D>>L)){
     G.push_back(A.back());
     if(t!=D/2)G.push_back({D-t,l,u,h});
   }
 }
 sort(G.begin(),G.end(),[](auto a,auto b){return a.t<b.t;});
 vector<Stats>st(L+1);
 for(size_t i=0;i<G.size();i++)for(size_t j=i;j<G.size();j++)for(size_t k=j;k<G.size();k++){
   auto x=G[i],y=G[j],z=G[k];
   I q=D*(x.t+y.t+z.t)-x.t*y.t-y.t*z.t-z.t*x.t;
   q=min(q,D*D-q);
   if(q<0||q>D*D/2)return 3;
   // Floor of the chord between certified lower Gaussian nodal values.
   auto idx=lower_bound(pos.begin(),pos.end(),q)-pos.begin();
   I out;
   if(pos[idx]==q)out=A[idx].lo;
   else{
     auto a=A[idx-1],b=A[idx];I w=pos[idx]-pos[idx-1];
     out=a.lo+(b.lo-a.lo)*(q-pos[idx-1])/w;
   }
   if(out<=0)return 4;
   // Maximize sum a_i sqrt(w_i) over w_i+w_j<=1 for all three pairs.
   // If the largest sqrt(w_i) exceeds 1/sqrt(2), both others can be
   // raised to sqrt(1-w_i); otherwise the all-equal choice dominates.
   I a=x.up*abs(D-y.t-z.t), b=y.up*abs(D-x.t-z.t), c=z.up*abs(D-x.t-y.t);
   I m=max({a,b,c}),s=a+b+c-m;
   B N=m>=s?B(m)*m+B(s)*s:B(m+s)*(m+s);
   B base=B(out)*D, den=base*base*(m>=s?1:2);
   int u=int((100000*N+den-1)/den);
   auto &stt=st[max({x.layer,y.layer,z.layer})];
   stt.n++;stt.fail+=(N>den);
   if(u>stt.upper){stt.upper=u;stt.ex={x.t,y.t,z.t};}
 }
 Stats acc;
 for(int h=2;h<=L;h++){
   auto s=st[h];acc.n+=s.n;acc.fail+=s.fail;
   if(s.upper>acc.upper){acc.upper=s.upper;acc.ex=s.ex;}
   if(h==4||h>=8)
     printf("window [2^-%d,1-2^-%d], unordered knot triples %ld, "
            "failed sufficient tests %ld, continuous squared upper %d/100000, "
            "representative worst bin (%ld,%ld,%ld)/%ld\n",
            h,h,acc.n,acc.fail,acc.upper,acc.ex[0],acc.ex[1],acc.ex[2],D);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"nae.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"nae.cpp"),"-o",str(path/"nae")],check=True)
    inp=f"{L} {D} {len(data)}\n"+"\n".join(" ".join(map(str,row)) for row in data)
    subprocess.run([str(path/"nae")],input=inp,text=True,check=True)
```
