```python
# Independent completeness check: compute v_i(B) entrywise, without using
# symmetry to fill triangle counts. Also find the closest endpoint comparisons.
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sympy as s

src = r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
constexpr int H=64;
int k,cap,ok[1201],K[H+1],a[H+1],b[H+1],c[H+1];
int V[H+1][H+1][H+1], deepest, emitted, frontier;
int get(int i,int j,int l,int h){
    if(j<0 || j>h || l<abs(i-j) || l>i+j) return 0;
    if(i==0) return j==l;
    return V[i][j][l];
}
bool check(int h,bool last,int n){
    // V[i][j][l] counts vertices in layer l at distance i from a
    // vertex in layer j. A walk from j to l via h+1 takes at least
    // 2h+2-j-l steps. Hence prefixes determine entries for i+j+l<=2h+1.
    int perimeter=last?3*h:2*h+1;
    for(int i=1;i<=h;++i) for(int j=0;j<=h;++j){
        int hi=min({h,i+j,perimeter-i-j});
        for(int l=abs(i-j);l<=hi;++l){
            int z=(a[j]-a[i-1])*get(i-1,j,l,h);
            if(j) z+=c[j]*get(i-1,j-1,l,h);
            if(j<h) z+=b[j]*get(i-1,j+1,l,h);
            if(i>=2) z-=b[i-2]*get(i-2,j,l,h);
            if(z<0 || z%c[i]) return false;
            z/=c[i];
            if(z>min(K[i],K[l])) return false;
            int w=K[j]*z;
            if(w%K[i] || w%K[l]) return false;
            if((i==j || j==l || i==l) && w%2) return false;
            if(last && i==j && j==l && 1LL*n*w%6) return false;
            V[i][j][l]=z;
        }
    }
    return true;
}
void dfs(int h,int used){
    deepest=max(deepest,h);
    int edges=K[h-1]*b[h-1];
    for(c[h]=max(1,c[h-1]);c[h]<=(h==1?1:k);++c[h]){
        if(edges%c[h]) continue;
        K[h]=edges/c[h]; int n=used+K[h];
        if(n>cap) continue;
        if(h>=2 && a[1]+2>b[h-1]+c[h]) continue;
        bool pass=true;
        for(int j=0;j<h;++j) if(b[j]<c[h-j]) pass=false;
        if(!pass) continue;
        for(b[h]=0;b[h]<=min(b[h-1],k-c[h]);++b[h]){
            bool last=b[h]==0;
            if(last && (h<5 || !ok[n])) continue;
            if(!last && n==cap) continue;
            a[h]=k-b[h]-c[h];
            if(a[h]>=K[h] || a[h]*K[h]%2) continue;
            if(last){
                bool parity=true;
                for(int j=1;j<=h;++j) if(n*K[j]%2) parity=false;
                if(!parity) continue;
            }
            if(!check(h,last,n)) continue;
            if(!last){
                if(h==H) ++frontier;
                else dfs(h+1,n);
            }else{
                ++emitted;
                printf("A %d %d",n,h);
                for(int j=0;j<h;++j) printf(" %d",b[j]);
                for(int j=1;j<=h;++j) printf(" %d",c[j]);
                puts("");
            }
        }
    }
}
int main(){
    for(k=5;k<=12;++k){
        fill(ok,ok+1201,0); cap=emitted=frontier=deepest=0;
        for(int n=k+1;n<=1200;++n){
            int D=n*k;
            if(D%2) continue;
            for(int g=2;g<=101;++g){
                int F=D/2-n+2-2*g;
                if(F>0 && D%F==0 && D/F>=3){ ok[n]=1; cap=n; break; }
            }
        }
        K[0]=1; b[0]=k; dfs(1,1);
        printf("Z %d %d %d %d\n",k,emitted,deepest,frontier);
    }
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"check.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"check.cpp"),"-o",str(p/"check")],check=True)
    lines=subprocess.check_output([str(p/"check")],text=True,timeout=90).splitlines()

x=s.Symbol("x")
X=s.Poly(x,x,domain=s.ZZ)
one=X**0
summary=[]; feasible=[]; adjacent=Counter(); closest={}; counts=Counter()
for line in lines:
    tag,*w=line.split()
    if tag=="Z":
        summary.append(tuple(map(int,w)))
        continue
    n,d,*v=map(int,w)
    b=v[:d]+[0]; c=[0]+v[d:]; k=b[0]
    a=[k-y-z for y,z in zip(b,c)]
    P,G=one,0*one
    for j in range(d,-1,-1):
        P,G=(X-a[j])*P-(b[j]*c[j+1]*G if j<d else 0),P
    dp=P.diff()
    facs=P.factor_list()[1]
    def integer_residue(f):
        U=(n*G).rem(f); W=dp.rem(f)
        assert not W.is_zero
        m,r=divmod(U.LC(),W.LC())
        return not r and 1<=m<=n and U==W.mul_ground(m)
    if not all(integer_residue(f) for f,e in facs):
        continue
    feasible.append((k,n,tuple(b[:-1]),tuple(c[1:])))
    ints=P.intervals(eps=s.Rational(1,10**18))
    assert len(ints)==d+1 and ints[-1][0]==(k,k)
    (lo,hi),_=ints[-2]
    f,=[g.to_field() for g,e in facs if g.eval(lo)*g.eval(hi)<=0]
    t=X.to_field()
    # Use the cosine recurrence itself, not the recurrence for S.
    u=[t**0,t.mul_ground(s.Rational(1,k))]
    for j in range(1,d):
        u.append(((t-a[j])*u[j]-c[j]*u[j-1]).mul_ground(s.Rational(1,b[j])).rem(f))
    assert ((t-a[d])*u[d]-c[d]*u[d-1]).rem(f).is_zero
    S=[((1-z)*(1-u[1]).invert(f)).rem(f) for z in u]

    def sign(z):
        global lo,hi
        if z.is_zero: return 0
        while True:
            L=U=0
            for coeff in z.all_coeffs():
                corners=L*lo,L*hi,U*lo,U*hi
                L,U=min(corners)+coeff,max(corners)+coeff
            if L>0: return 1
            if U<0: return -1
            mid=(lo+hi)/2
            assert lo<hi
            if f.eval(lo)*f.eval(mid)<=0: hi=mid
            else: lo=mid

    for j in range(1,d):
        adjacent[sign((j+1)**2*S[j]-j*j*S[j+1])]+=1
    for i in range(d//2+1,d):
        for e in ([d-1,d] if i<d-1 else [d]):
            key="T_i/T_"+("d-1" if e==d-1 else "d") if i<d-1 else "T_(d-1)/T_d"
            counts[key]+=1
            R=(S[e]*S[i].invert(f)).mul_ground(s.Rational(i*i,e*e)).rem(f)
            assert sign(1-R)>0 and sign(R)>0
            L,U=0,10**6
            while U-L>1:
                mid=(L+U)//2
                if sign(R.mul_ground(10**6)-mid)>0: L=mid
                else: U=mid
            info=(k,n,d,i,e,str(R.as_expr()),str(f.as_expr()),str(lo),str(hi))
            if key not in closest or U>closest[key][0]:
                closest[key]=(U,[info])
            elif U==closest[key][0]:
                closest[key][1].append(info)
print("Independent enumeration (k, arrays, deepest, truncated):",summary)
print("Spectral survivors by valency:",sorted(Counter(k for k,n,b,c in feasible).items()))
print("Signs of T_(j+1)-T_j over ALL adjacent indices:",sorted(adjacent.items()))
for key,(upper,rows) in sorted(closest.items()):
    print(key,"comparisons",counts[key],"largest ceil(10^6 * ratio)",upper)
    print("Attainers of that bin (k,n,d,i,e,ratio,minpoly,lo,hi):",rows)
```
