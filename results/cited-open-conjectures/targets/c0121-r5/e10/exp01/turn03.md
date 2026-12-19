```python
import itertools, functools, collections, subprocess, tempfile, time
from pathlib import Path
from fractions import Fraction
import sympy as sp

start=time.monotonic()
edge=lambda a,b:tuple(sorted((a,b)))
bd={edge(i,(i+1)%9) for i in range(9)}
D=[e for e in itertools.combinations(range(9),2) if e not in bd]
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
@functools.cache
def tri(a,b):
    if b-a<=1:return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,k),(k,b)) if e not in bd)))
                 for k in range(a+1,b) for L in tri(a,k) for R in tri(k,b))
Ts=set(tri(0,8)); seen=set(); reps=[]
for T in sorted(Ts):
    if T in seen:continue
    orbit={tuple(sorted(edge((k+s*a)%9,(k+s*b)%9) for a,b in T)) for k in range(9) for s in (-1,1)}
    U=min(t for t in orbit if (0,7) in t)
    reps.append(tuple(e for e in U if e!=(0,7))+((0,7),));seen.update(orbit)
assert len(Ts)==len(seen)==429 and len(reps)==27

def mul(A,B):
    C=collections.Counter()
    for a,v in A.items():
        for b,w in B.items():C[tuple(x+y for x,y in zip(a,b))]+=v*w
    return C
z=(0,)*6
units=[tuple(int(i==j) for i in range(6)) for j in range(6)]
def chart(T):
    basis=dict(zip(T,units))
    @functools.cache
    def P(e):
        if e in bd:return collections.Counter({z:1})
        if e in basis:return collections.Counter({basis[e]:1})
        a,b=e;c,d=next(t for t in (T[-1],)+T[:-1] if cross(t,e))
        A=mul(P(edge(a,c)),P(edge(b,d)))+mul(P(edge(a,d)),P(edge(b,c)))
        return collections.Counter({tuple(x-y for x,y in zip(h,basis[c,d])):v for h,v in A.items()})
    for a,b,c,d in itertools.combinations(range(9),4):
        assert mul(P((a,c)),P((b,d)))==mul(P((a,b)),P((c,d)))+mul(P((a,d)),P((b,c)))
    B=sp.zeros(6)
    for a,b,c in itertools.combinations(range(9),3):
        F=((a,b),(b,c),(a,c))
        if all(e in bd or e in T for e in F):
            for f,g in zip(F,F[1:]+F[:1]):
                if f in T and g in T:
                    j,k=T.index(f),T.index(g);B[j,k]+=1;B[k,j]-=1
    assert abs(B.det())==1
    V=B.inv(); vec=lambda h:tuple(map(int,V*sp.Matrix(h)))
    step=[vec(u) for u in units];assert max(abs(i) for v in step for i in v)==1
    lines=[" ".join(map(str,v)) for v in step];E=[e for e in D if e not in T]
    ears=set(range(9))-{v for e in T for v in e}
    M=[]
    for i,e in enumerate(E):
        U={vec(h):w for h,w in P(e).items()};m=tuple(map(min,zip(*U)));M.append(m)
        H={tuple(a-b for a,b in zip(u,m)):w for u,w in U.items()}
        assert all(t in (0,1) for h in H for t in h) and sum(H.values())<=21
        width=sum(1<<j for j in range(6) if any(h[j] for h in H))
        ok=sum(1<<j for j,f in enumerate(E) if j>=i and not cross(e,f))
        eb=sum(1<<v for v in e if v in ears)
        nums=[ok,eb,width,len(H)]+[n for h,w in H.items() for n in (sum(t<<(3*j) for j,t in enumerate(h)),w)]
        lines.append(" ".join(map(str,nums)))
    return "\n".join(lines)+"\n",E,M,B,P

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <map>
using namespace std;
using U=uint64_t;using W=__uint128_t;
constexpr int K=1<<18,pad=K/7+4;
struct Poly{vector<unsigned>a;vector<int> ix;Poly():a(K+2*pad){} unsigned* ptr(){return a.data()+pad;}}P[7];
int delta[6][6],step_[6],ok[21],eb[21],width_[21],path_[6],ec[9];
unsigned char room[6][K];
vector<pair<int,unsigned>> A[21];
struct Best{U n=0,d=1;int j=-1,h=0,L=0,C=0,R=0,len=0,ear=-1;array<int,6> path{};};
bool better(const Best&a,const Best&b){return W(a.n)*b.d>W(b.n)*a.d;}
struct Stats{U cases=0,terms=0,rows=0,trip=0,eq=0;} st[7];
Best all;map<int,Best> elig;
void pr(const Best& b){cout<<b.j<<" "<<b.h<<" "<<b.L<<" "<<b.C<<" "<<b.R<<" "<<b.ear;for(int k=0;k<b.len;k++)cout<<" "<<b.path[k];cout<<"\n";}
void fail(const char*t,int d,int j,int h){
    cout<<"F "<<t<<" "<<j<<" "<<h;for(int k=0;k<d;k++)cout<<" "<<path_[k];cout<<endl;exit(2);
}
void visit(int mask,int d,array<int,6> bnd,int distinct){
    auto a=P[d].ptr();auto& ix=P[d].ix;auto& s=st[d];s.cases++;s.terms+=ix.size();
    Best cand;
    for(int j=0;j<6;j++){
        int w=d,v=step_[j];
        for(int i=0;i<6;i++)if(delta[j][i])w=min(w,bnd[i]);
        if(w==0){s.rows+=ix.size();continue;}
        for(int h:ix){
            if(a[h-v])continue;
            s.rows++;
            if(w==1)continue;
            unsigned x=0,y=a[h];bool ended=false,desc=false;
            int lim=min(w,int(room[j][h]));
            for(int t=1,k=h+v;t<=lim;t++,k+=v){
                unsigned zz=a[k];if(!zz){ended=true;continue;}
                if(ended)fail("gap",d,j,k);
                if(desc && y<zz)fail("valley",d,j,k);
                if(y>zz)desc=true;
                if(x){
                    U lr=U(x)*zz,cc=U(y)*y;
                    if(lr>cc)fail("det",d,j,k-v);
                    s.trip++;s.eq+=(lr==cc);
                    if(W(lr)*cand.d>W(cc)*cand.n){
                        cand.n=lr;cand.d=cc;cand.j=j;cand.h=k-v;cand.L=x;cand.C=y;cand.R=zz;
                    }
                }
                x=y;y=zz;
            }
        }
    }
    if(cand.n){
        cand.len=d;copy(path_,path_+d,cand.path.begin());
        for(int v=8;v>=0;v--)if(ec[v]>=3){cand.ear=v;break;}
        if(better(cand,all))all=cand;
        if(cand.ear>=0 && better(cand,elig[distinct]))elig[distinct]=cand;
    }
    if(d==6)return;
    auto b=P[d+1].ptr();auto& dst=P[d+1].ix;
    while(mask){
        int i=__builtin_ctz(unsigned(mask)),avail=mask&ok[i];mask&=mask-1;
        for(auto [shift,scale]:A[i])for(int h:ix){
            int k=h+shift;if(!b[k])dst.push_back(k);b[k]+=a[h]*scale;
        }
        auto nb=bnd;for(int t=0;t<6;t++)nb[t]+=(width_[i]>>t)&1;
        int ebit=(distinct&(1<<i))?0:eb[i];
        for(int bits=ebit;bits;bits&=bits-1)ec[__builtin_ctz(unsigned(bits))]++;
        path_[d]=i;visit(avail,d+1,nb,distinct|(1<<i));
        for(int bits=ebit;bits;bits&=bits-1)ec[__builtin_ctz(unsigned(bits))]--;
        for(int h:dst)b[h]=0;dst.clear();
    }
}
int main(){
    for(int j=0;j<6;j++){
        for(int i=0;i<6;i++){cin>>delta[j][i];step_[j]+=(1<<(3*i))*delta[j][i];}
        for(int h=0;h<K;h++){
            int n=6;for(int i=0;i<6;i++){int t=(h>>(3*i))&7;
                if(delta[j][i]==1)n=min(n,6-t);if(delta[j][i]==-1)n=min(n,t);}
            room[j][h]=max(0,n);
        }
    }
    for(int i=0;i<21;i++){int n;cin>>ok[i]>>eb[i]>>width_[i]>>n;
        for(int k=0;k<n;k++){int h;unsigned c;cin>>h>>c;A[i].push_back({h,c});}}
    if(!cin)return 3;
    P[0].ptr()[0]=1;P[0].ix={0};visit((1<<21)-1,0,{},0);
    for(auto s:st)cout<<"S "<<s.cases<<" "<<s.terms<<" "<<s.rows<<" "<<s.trip<<" "<<s.eq<<"\n";
    cout<<"A ";pr(all);
    vector<Best> sel;for(auto& kv:elig)sel.push_back(kv.second);
    stable_sort(sel.begin(),sel.end(),better);
    for(int i=0;i<min(8,int(sel.size()));i++){cout<<"E ";pr(sel[i]);}
}
'''
def run():
    totals=[[0]*5 for _ in range(7)];best=[];eligible=[]
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);(tmp/"scan.cpp").write_text(cpp)
        subprocess.run(["g++","-std=c++17","-O3",str(tmp/"scan.cpp"),"-o",str(tmp/"scan")],check=True)
        for it,T in enumerate(reps):
            inp,E,M,B,P=chart(T)
            r=subprocess.run([str(tmp/"scan")],input=inp,text=True,capture_output=True)
            rows=[];loc=[]
            def alpha(h,path):
                v=[((h>>(3*j))&7)+sum(M[i][j] for i in path) for j in range(6)]
                return tuple(map(int,B*sp.Matrix(v)))
            for line in r.stdout.splitlines():
                tag,*args=line.split()
                if tag=="F":
                    kind,j,h,*path=args;j,h=int(j),int(h);path=list(map(int,path));a=alpha(h,path)
                    polys=collections.Counter({z:1})
                    for i in path:polys=mul(polys,P(E[i]))
                    row=sorted((v[j],c) for v,c in polys.items() if all(q==j or v[q]==a[q] for q in range(6)))
                    print("FAIL RECONSTRUCTION",kind,T,[E[i] for i in path],j,a,row,flush=True);return
                args=list(map(int,args))
                if tag=="S":rows.append(args);continue
                j,h,L,C,R,ear,*path=args
                rec=(Fraction(L*R,C*C),it,ear,tuple(E[i] for i in path),j,alpha(h,path),(L,C,R))
                (best if tag=="A" else eligible).append(rec)
                if tag=="E":loc.append(rec)
            r.check_returncode();assert len(rows)==7
            for d,row in enumerate(rows):
                for k,v in enumerate(row):totals[d][k]+=v
            print(it,"cases",sum(x[0] for x in rows),"ear max",str(loc[0][0]) if loc else None,
                  "seconds",round(time.monotonic()-start,1),flush=True)
    assert sum(v[0] for v in totals)==567532
    print("depth rows: cases, terms, slices, positive triples, equalities",totals)
    print("strongest overall",max(best))
    eligible.sort(key=lambda t:-t[0])
    for rec in eligible[:12]:print("ELITE",rec,"seed",reps[rec[1]])
run()
```
