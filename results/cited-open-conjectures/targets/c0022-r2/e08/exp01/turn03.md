```python
import collections
import pathlib
import subprocess
import tempfile
import sympy as sp

# Regenerate the Euler-compatible arrays without assuming k_i >= k for i < d.
# Count every prefix that reaches the depth cap instead of silently dropping it.
src = r'''
#include <algorithm>
#include <cstdio>
using namespace std;
constexpr int H=70;
int k,limitN,ok[1201],b[H+2],c[H+2],a[H+2],K[H+2];
int V[3*H+2][H+1][H+1];
int deepest,nout,front;
int val(int i,int j,int h,int depth){
    if(min({i,j,h})<0 || max({i,j,h})>depth) return 0;
    if(i>j) swap(i,j);
    if(j>h) swap(j,h);
    if(i>j) swap(i,j);
    if(i+j<h) return 0;
    if(i==0) return j==h?K[h]:0;
    return V[i+j+h][i][j];
}
bool perimeter(int p,int depth){
    for(int i=1;3*i<=p;++i)
      for(int j=max({i,p-i-depth,(p+1)/2-i});2*j<=p-i;++j){
        int h=p-i-j;
        int x=b[h-1]*val(i-1,j,h-1,depth)
             +(a[h]-a[i-1])*val(i-1,j,h,depth);
        if(h<depth) x+=c[h+1]*val(i-1,j,h+1,depth);
        if(i>=2) x-=b[i-2]*val(i-2,j,h,depth);
        if(x<0 || x%c[i]) return false;
        int v=x/c[i];
        if(v%K[i] || v%K[j] || v%K[h]) return false;
        if(v>min({K[i]*K[j],K[j]*K[h],K[h]*K[i]})) return false;
        if((i==j || j==h) && v%2) return false;
        V[p][i][j]=v;
      }
    return true;
}
void dfs(int h,int used){
    deepest=max(deepest,h);
    int numerator=K[h-1]*b[h-1];
    for(c[h]=max(1,c[h-1]);c[h]<=(h==1?1:k);++c[h]){
        if(numerator%c[h]) continue;
        K[h]=numerator/c[h];
        int n=used+K[h];
        if(n>limitN) continue;
        if(h>=2 && a[1]+2>b[h-1]+c[h]) continue;
        bool admissible=true;
        for(int t=0;t<h;++t) if(b[t]<c[h-t]) admissible=false;
        if(!admissible) continue;
        for(b[h]=0;b[h]<=min(b[h-1],k-c[h]);++b[h]){
            bool last=!b[h];
            if(last && (h<5 || !ok[n])) continue;
            if(!last && n==limitN) continue;
            a[h]=k-b[h]-c[h];
            if(a[h]>=K[h] || a[h]*K[h]%2) continue;
            if(!perimeter(2*h,h) || !perimeter(2*h+1,h)) continue;
            if(!last){
                if(h==H) ++front; else dfs(h+1,n);
                continue;
            }
            bool pass=true;
            for(int p=2*h+2;p<=3*h && pass;++p) pass=perimeter(p,h);
            for(int t=1;t<=h && pass;++t)
                if(n*K[t]%2 || 1LL*n*val(t,t,t,h)%6) pass=false;
            if(!pass) continue;
            ++nout;
            printf("A %d %d",n,h);
            for(int t=0;t<h;++t) printf(" %d",b[t]);
            for(int t=1;t<=h;++t) printf(" %d",c[t]);
            puts("");
        }
    }
}
int main(){
    for(k=5;k<=12;++k){
        fill(ok,ok+1201,0); limitN=front=nout=deepest=0;
        for(int n=k+1;n<=1200;++n){
            int D=k*n;
            if(D%2) continue;
            for(int g=2;g<=101;++g){
                int F=2-2*g-n+D/2;
                if(F>0 && D%F==0 && D/F>=3){
                    ok[n]=1; limitN=n; break;
                }
            }
        }
        K[0]=1; b[0]=k; dfs(1,1);
        printf("Z %d %d %d %d\n",k,nout,deepest,front);
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p = pathlib.Path(tmp)
    (p/"arrays.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"arrays.cpp"),"-o",str(p/"arrays")],check=True)
    lines = subprocess.check_output([str(p/"arrays")],text=True,timeout=60).splitlines()

arrays = []
for line in lines:
    tag,*values = line.split()
    if tag=="Z":
        print("k, array count, deepest call, truncated prefixes:",*values,flush=True)
        continue
    n,d,*v = map(int,values)
    assert len(v)==2*d
    arrays.append((n,tuple(v[:d]),tuple(v[d:])))
assert len(set(arrays))==len(arrays)

x=sp.Symbol("x")
X=sp.Poly(x,x,domain=sp.ZZ)
one=sp.Poly(1,x,domain=sp.ZZ)

def spectral(n,b,c):
    # For B the layer matrix, ((xI-B)^-1)_00 = G/P.
    # In a realized graph, its residue at theta is multiplicity(theta)/n.
    d=len(b); k=b[0]
    b=(*b,0); c=(0,*c)
    a=[k-bi-ci for bi,ci in zip(b,c)]
    tail,tail2=one,0*one
    for j in range(d,-1,-1):
        if j==0:
            G=tail
        tail,tail2=(X-a[j])*tail-(b[j]*c[j+1]*tail2 if j<d else 0),tail
    P=tail
    deriv=P.diff()
    facs=P.factor_list()[1]
    result=[]
    for f,exponent in facs:
        assert exponent==1
        N=(n*G).rem(f); D=deriv.rem(f)
        assert not D.is_zero
        m,r=divmod(N.LC(),D.LC())
        if r or not 1<=m<=n or N!=D.mul_ground(m):
            return None
        result.append((f,int(m)))
    assert sum(f.degree()*m for f,m in result)==n
    return P,result

def score_screen(b,c,P,facs):
    d=len(b); k=b[0]
    roots=P.intervals(eps=sp.Rational(1,2**32))
    assert len(roots)==d+1 and roots[-1][0]==(k,k)
    (lo,hi),_=roots[-2]
    selected=[f for f,m in facs if f.eval(lo)*f.eval(hi)<=0]
    assert len(selected)==1
    f=selected[0].set_domain(sp.QQ)
    t=X.set_domain(sp.QQ)
    S=[0*t,0*t+1]
    for j in range(1,d):
        a=k-b[j]-c[j-1]
        z=(k+(t-a)*S[j]-c[j-1]*S[j-1]).mul_ground(sp.Rational(1,b[j]))
        S.append(z.rem(f))
    assert (k+(t-(k-c[-1]))*S[d]-c[-1]*S[d-1]).rem(f).is_zero

    def sign(z):
        nonlocal lo,hi
        if z.is_zero:
            return 0
        while True:
            L=U=0
            for coeff in z.all_coeffs():
                corners=(L*lo,L*hi,U*lo,U*hi)
                L=min(corners)+coeff; U=max(corners)+coeff
            if L>0: return 1
            if U<0: return -1
            assert lo<hi
            mid=(lo+hi)/2
            if f.eval(lo)*f.eval(mid)<=0: hi=mid
            else: lo=mid

    def margin(i,e):
        return S[e].mul_ground(i*i)-S[i].mul_ground(e*e)
    cases=[(i,sign(margin(i,d-1)),sign(margin(i,d))) for i in range(d//2+1,d-1)]
    endpoint=sign(margin(d-1,d))
    return cases,endpoint,(str(f.as_expr()),str(lo),str(hi)),S

by_k=collections.Counter()
by_d=collections.Counter()
signs=collections.Counter()
endpoints=collections.Counter()
hits=[]
feasible=[]
examples={}
for n,b,c in arrays:
    spec=spectral(n,b,c)
    if spec is None:
        continue
    P,facs=spec
    cases,end,root,S=score_screen(b,c,P,facs)
    k=b[0]; d=len(b)
    by_k[k]+=1; by_d[d]+=1
    endpoints[end]+=1
    feasible.append((n,b,c))
    for i,s1,s2 in cases:
        signs[s1,s2]+=1
        if s1==s2==1:
            hits.append((n,b,c,i,root,str((i*i*S[d-1]-(d-1)**2*S[i]).as_expr()),
                         str((i*i*S[d]-d*d*S[i]).as_expr())))
    key=(d,end)
    if key not in examples:
        examples[key]=(n,b,c,root,[(i,str(S[i].as_expr())) for i in range(d//2+1,d+1)])

print("Integer-multiplicity arrays by k:",sorted(by_k.items()))
print("Integer-multiplicity arrays by d:",sorted(by_d.items()))
print("Interior sign pairs (vs d-1, vs d):",sorted(signs.items()))
print("Endpoint sign(d-1 vs d):",sorted(endpoints.items()))
print("Strict double-positive formal candidates:",hits)
print("One exact example per (diameter,endpoint sign):",sorted(examples.items()))
if len(feasible)<=100:
    print("All integer-multiplicity arrays:",feasible)
```
