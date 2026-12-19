```python
import itertools, json, os, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import sympy as sp

start = time.monotonic()
E = list(itertools.combinations(range(8), 2))
bd = [e for e in E if e[1]-e[0] in (1, 7)]
ds = [e for e in E if e not in bd]
T0 = ((0,2),(0,3),(3,6),(3,7),(4,6))
fac = ((0,5),(1,5),(2,5))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
def canon(T):
    return min(tuple(sorted(tuple(sorted(((a*k+h)%8,(b*k+h)%8))) for a,b in T))
               for k in (-1,1) for h in range(8))
Ts = [T for T in itertools.combinations(ds,5)
      if not any(cross(e,f) for e,f in itertools.combinations(T,2))]
reps = [T0]+sorted({canon(T) for T in Ts}-{canon(T0)})
assert (len(Ts),len(reps))==(132,12)
# p_ab -> s^(u_a+u_b) p_ab converts the marked edge 07 to any marked edge,
# with s replaced by s^eps in the original chart. Seed rescaling contributes
# only a monomial whose exponent is affine in the slice index.
for edge in bd:
    b=[int(tuple(sorted((i,(i+1)%8)))==edge) for i in range(8)]
    eps=sum((-1)**(7-i)*v for i,v in enumerate(b))
    b[7]-=eps
    u=[0]
    for v in b[:-1]: u.append(v-u[-1])
    assert abs(eps)==1 and all(u[i]+u[(i+1)%8]==b[i] for i in range(8))

step=[64**i for i in range(5)]
off=32*sum(step)
def coords(k): return tuple((k+off)//z%64-32 for z in step)
def mult(A,B):
    C={}
    for (i,r),a in A.items():
        for (j,t),b in B.items():
            k=(i+j,r+t); C[k]=C.get(k,0)+a*b
    return C
def add(A,B):
    C=A.copy()
    for k,b in B.items(): C[k]=C.get(k,0)+b
    return C
def chart(T):
    p={e:{(0,int(e==(0,7))):1} for e in bd}
    p.update({e:{(v,0):1} for e,v in zip(T,step)})
    def ex(e):
        if e not in p:
            f=next(f for f in T if cross(e,f))
            a,b,c,d=sorted((*e,*f))
            C=add(mult(ex((a,b)),ex((c,d))),mult(ex((a,d)),ex((b,c))))
            p[e]={(k-step[T.index(f)],r):v for (k,r),v in C.items()}
        return p[e]
    for e in E: ex(e)
    for a,b,c,d in itertools.combinations(range(8),4):
        assert mult(p[a,c],p[b,d])==add(mult(p[a,b],p[c,d]),mult(p[a,d],p[b,c]))
    return p

source=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using I=int64_t;
struct CF { uint32_t v[9]={}; int lo=9,hi=-1; };
using P=unordered_map<I,CF>;
struct Term { I k; int r,a; };
int nv,active,compat[20],pathv[8],choosev[17][17];
vector<Term> vs[20];
I st[5],off;
struct Stats { I polys=0,rows=0,trip=0,mixed=0,zero=0,fold=0,iso=0; } stats[3];
void detail(const char *tag,int dep,int j,I key){
    cout<<tag<<" "<<dep;
    for(int i=0;i<dep;i++) cout<<" "<<pathv[i];
    cout<<" "<<j;
    for(I s:st) cout<<" "<<(((key+off)/s)%64-32);
}
bool halfline(const I *h,int n,bool rev){
    for(int j=0;j<=n;j++){
        __int128 t=0;
        for(int i=j;i<=n;i++) t+=(__int128)choosev[i][j]*h[rev?n-i:i];
        if(t<0) return false;
    }
    return true;
}
void test(const CF& l,const CF& c,const CF& r,int dep,int j,I k,Stats &s){
    s.trip++;
    I h[17]={};
    for(int a=c.lo;a<=c.hi;a++) if(c.v[a]){
        h[2*a]+=(I)c.v[a]*c.v[a];
        for(int b=a+1;b<=c.hi;b++) h[a+b]+=2*(I)c.v[a]*c.v[b];
    }
    for(int a=l.lo;a<=l.hi;a++) if(l.v[a])
        for(int b=r.lo;b<=r.hi;b++) h[a+b]-=(I)l.v[a]*r.v[b];
    int lo=min(2*c.lo,l.lo+r.lo),hi=max(2*c.hi,l.hi+r.hi);
    while(lo<=hi && h[lo]==0) lo++;
    if(lo>hi){s.zero++;return;}
    while(h[hi]==0) hi--;
    if(*min_element(h+lo,h+hi+1)>=0) return;
    s.mixed++;
    if(halfline(h+lo,hi-lo,false) && halfline(h+lo,hi-lo,true)){s.fold++;return;}
    s.iso++;
    detail("ISO",dep,j,k);
    for(int i=0;i<=hi;i++) cout<<" "<<h[i];
    cout<<'\n';
}
void check(const P& p,int dep,int nd){
    Stats &s=stats[min(nd,3)-1];
    s.polys++;
    for(int j=0;j<5;j++) if(active>>j&1){
        I z=st[j];
        unordered_set<I> starts;
        starts.reserve(p.size());
        for(const auto &[k,v]:p) if(!p.count(k-z)){
            int q=((k+off)/z)%64-32;
            if(!starts.insert(k-q*z).second){
                detail("GAP",dep,j,k);cout<<endl;exit(2);
            }
            s.rows++;
            auto c=p.find(k+z);
            if(c==p.end()) continue;
            const CF *l=&v;
            I pos=k+z;
            for(auto r=p.find(pos+z);r!=p.end();r=p.find(pos+z)){
                test(*l,c->second,r->second,dep,j,pos,s);
                l=&c->second;c=r;pos+=z;
            }
        }
    }
}
void grow(const P& p,int avail,int dep,int nd){
    for(int mask=avail;mask;mask&=mask-1){
        int i=__builtin_ctz((unsigned)mask);
        P child;child.reserve(2*p.size()+16);
        for(const auto &[k,v]:p) for(const auto &z:vs[i]){
            CF &u=child[k+z.k];
            u.lo=min(u.lo,v.lo+z.r);u.hi=max(u.hi,v.hi+z.r);
            for(int b=v.lo;b<=v.hi;b++) u.v[b+z.r]+=v.v[b]*z.a;
        }
        int d=nd+(!dep || pathv[dep-1]!=i);pathv[dep]=i;
        check(child,dep+1,d);
        if(dep+1<8) grow(child,mask&compat[i],dep+1,d);
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<=16;i++){
        choosev[i][0]=choosev[i][i]=1;
        for(int j=1;j<i;j++) choosev[i][j]=choosev[i-1][j-1]+choosev[i-1][j];
    }
    cin>>nv>>active;
    for(int i=0;i<nv;i++){
        int n;cin>>compat[i]>>n;
        for(int j=0;j<n;j++){Term z;cin>>z.k>>z.r>>z.a;vs[i].push_back(z);}
    }
    for(int i=0;i<5;i++){st[i]=I(1)<<(6*i);off+=32*st[i];}
    P root;root[0].lo=root[0].hi=0;root[0].v[0]=1;
    grow(root,(1<<nv)-1,0,0);
    for(auto s:stats)
        cout<<"DONE "<<s.polys<<" "<<s.rows<<" "<<s.trip<<" "<<s.mixed<<" "<<s.zero<<" "<<s.fold<<" "<<s.iso<<'\n';
}
'''
s=sp.Symbol("s")
def negative_weight(h):
    while h and not h[0]: h=h[1:]
    if not h: return None
    f=sp.Poly.from_list(h[::-1],s,domain=sp.ZZ)
    eps=sp.Rational(1)
    while True:
        roots=[i for i,m in f.intervals(inf=0,eps=eps)]
        if (not roots or roots[0][0]>0) and all(roots[j][1]<roots[j+1][0] for j in range(len(roots)-1)):
            break
        eps/=4
    pts=([sp.Rational(1)] if not roots else [roots[0][0]/2]+
         [(a[1]+b[0])/2 for a,b in zip(roots,roots[1:])]+[roots[-1][1]+1])
    return next((t for t in pts if f.eval(t)<0),None)

tot=[[0]*7 for _ in range(3)]
with tempfile.TemporaryDirectory(prefix="octtilt_") as tmp:
    path=Path(tmp)
    (path/"scan.cc").write_text(source)
    subprocess.run(["g++","-std=c++17","-O3",str(path/"scan.cc"),"-o",str(path/"scan")],check=True)
    for n,T in enumerate(reps):
        p=chart(T)
        vs=[e for e in ds if e not in T]
        # Vertex grading deg(p_ab)=(-1)^a+(-1)^b makes every omitted
        # direction a singleton or empty; all boundary edges have degree zero.
        active=sum(1<<j for j,(a,b) in enumerate(T) if (a-b)%2)
        lines=[f"{len(vs)} {active}"]
        for e in vs:
            A=p[e]
            assert sum(A.values())**8<2**31
            assert all(0<=r<=1 and max(map(abs,coords(k)))<=3 and
                       sum(x*y for x,y in zip(coords(k),step))==k for k,r in A)
            compat=sum(1<<j for j,f in enumerate(vs) if not cross(e,f))
            lines.append(f"{compat} {len(A)}")
            lines.extend(f"{k} {r} {v}" for (k,r),v in A.items())
        if n==0:
            A=mult(p[fac[0]],p[fac[2]])
            for _ in range(6): A=mult(A,p[fac[1]])
            row=[]
            for q in (-1,0,1):
                k=sum(x*y for x,y in zip((-6,0,q,-8,-8),step))
                row.append(sum(v*s**r for (i,r),v in A.items() if i==k))
            h=sp.Poly((row[1]**2-row[0]*row[2])/s**2,s) if False else sp.Poly(sp.cancel((row[1]**2-row[0]*row[2])/s**2),s)
            print("extremal triple at 1",*[int(x.subs(s,1)) for x in row],
                  "normalized determinant coefficients low to high",h.all_coeffs()[::-1],flush=True)
        proc=subprocess.run([str(path/"scan")],input="\n".join(lines)+"\n",text=True,stdout=subprocess.PIPE)
        done=[]; cache={}
        for line in proc.stdout.splitlines():
            a=line.split()
            if a[0]=="DONE":
                done.append(list(map(int,a[1:])))
                continue
            d=int(a[1]); factors=[vs[int(j)] for j in a[2:2+d]]
            j=int(a[2+d]); xyz=tuple(map(int,a[3+d:8+d]))
            if a[0]=="ISO":
                co=tuple(map(int,a[8+d:]))
                if co not in cache: cache[co]=negative_weight(co)
                w=cache[co]
                if w is None: continue
            else:
                assert a[0]=="GAP"
                w=sp.Rational(1)
            A={(0,0):1}
            for e in factors: A=mult(A,p[e])
            row={}
            for (k,r),v in A.items():
                x=coords(k)
                if x[:j]+x[j+1:]==xyz[:j]+xyz[j+1:]:
                    row[x[j]]=row.get(x[j],0)+v*s**r
            print("HIT",a[0],"T",T,"factors",factors,"j (zero-based)",j,
                  "center",xyz,"weight",w,"full symbolic row",sorted(row.items()),flush=True)
            raise SystemExit
        proc.check_returncode()
        assert len(done)==3
        for b in range(3):
            tot[b]=[x+y for x,y in zip(tot[b],done[b])]
        print("seed",n,T,"positive-flank triples",sum(b[2] for b in done),
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("totals: products, nonempty unforced slices, positive-flank triples, determinants with negative coefficient, identically zero, two-halfline certificates, exact root isolations")
for label,b in zip(("single","two distinct",">=3 distinct"),tot): print(label,b)
```
