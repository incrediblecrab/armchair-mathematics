```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
import tempfile, subprocess, time

start=time.monotonic()
edge=lambda a,b:tuple(sorted((a,b)))
bd={edge(i,(i+1)%9) for i in range(9)}
diag=[e for e in combinations(range(9),2) if e not in bd]
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
@cache
def tri(a,b):
    if b-a<=1:return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,k),(k,b)) if e not in bd)))
                 for k in range(a+1,b) for L in tri(a,k) for R in tri(k,b))
def image(T,k,s):
    return tuple(sorted(edge((k+s*a)%9,(k+s*b)%9) for a,b in T))
seeds=[tuple(e for e in T if e!=(0,7))+((0,7),)
       for T in sorted(set(tri(0,8))) if (0,7) in T and T<=image(T,7,-1)]
assert len(seeds)==66
Z=(0,)*6
unit=[tuple(int(i==j) for i in range(6)) for j in range(6)]
def mul(A,B):
    C=Counter()
    for a,v in A.items():
        for b,w in B.items():C[tuple(x+y for x,y in zip(a,b))]+=v*w
    return C
@cache
def chart(T):
    basis=dict(zip(T,unit))
    @cache
    def P(e):
        if e in bd:return Counter({Z:1})
        if e in basis:return Counter({basis[e]:1})
        a,b=e;c,d=next(t for t in (T[-1],)+T[:-1] if cross(e,t))
        A=mul(P(edge(a,c)),P(edge(b,d)))+mul(P(edge(a,d)),P(edge(b,c)))
        return Counter({tuple(x-y for x,y in zip(v,basis[c,d])):w for v,w in A.items()})
    E=[(u,8) for u in range(1,7)]+[e for e in diag if 8 not in e and e not in T]
    M=[];inp=[]
    for i,e in enumerate(E):
        U=P(e);m=tuple(map(min,zip(*U)));M.append(m)
        assert all(0<=x-y<=2 for v in U for x,y in zip(v,m)) and sum(U.values())<=21
        H={sum((x-y)<<(5*k) for k,(x,y) in enumerate(zip(v,m))):w for v,w in U.items()}
        assert len(H)==len(U)
        mask=sum(1<<j for j,f in enumerate(E) if j>=i and not cross(e,f))
        inp.append(" ".join(map(str,[mask,len(H)]+[x for h,w in H.items() for x in (h,w)])))
    return E,M,"\n".join(inp)+"\n",P

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;using W=__uint128_t;using K=uint32_t;
struct Term{K k;U c;};
vector<Term> H[21],p,b;vector<unsigned> slots;
array<int,21> pw{};int ok[21];
U cases=0,terms=0,rows=0,trip=0,eq=0;
struct Best{U l=0,c=1,r=0;K k=0;int j=-1;array<int,21>w{};}best[6];
int cmp(W a,W b,W c,W d){
    if(((a|b|c|d)>>64)==0){W l=a*d,r=b*c;return (l>r)-(l<r);}
    int sign=1;
    for(;;){
        W x=a/b,y=c/d;
        if(x!=y)return x>y?sign:-sign;
        a%=b;c%=d;
        if(!a || !c)return sign*(int(a!=0)-int(c!=0));
        swap(a,b);swap(c,d);sign=-sign;
    }
}
unsigned mix(unsigned x){x^=x>>16;x*=0x7feb352d;x^=x>>15;x*=0x846ca68b;x^=x>>16;return x;}
void multiply(int i){
    size_t s=2;while(s<2*p.size()*H[i].size())s*=2;
    slots.assign(s,0);b.clear();
    for(auto a:p)for(auto f:H[i]){
        K k=a.k+f.k;unsigned v=mix(k)&(s-1);
        while(slots[v] && b[slots[v]-1].k!=k)v=(v+1)&(s-1);
        if(slots[v])b[slots[v]-1].c+=a.c*f.c;
        else {slots[v]=b.size()+1;b.push_back({k,a.c*f.c});}
    }
    p.swap(b);
}
void fail(const char*t,int j,K k){
    cout<<"F "<<t<<" "<<j<<" "<<k;for(auto u:pw)cout<<" "<<u;cout<<endl;exit(2);
}
void test(int ns){
    vector<int> f;
    for(int i=0;i<21;i++)for(int t=0;t<pw[i];t++)f.push_back(i);
    assert(f.size()<=12 && ns>=3 && ns<=5);
    sort(f.begin(),f.end(),[](int i,int j){return H[i].size()<H[j].size();});
    p={{0,1}};for(int i:f)multiply(i);
    sort(p.begin(),p.end(),[](auto a,auto b){return a.k<b.k;});
    cases++;terms+=p.size();b.resize(p.size());
    auto& w=best[ns];
    for(int j=0;j<6;j++){
        K mask=31u<<(5*j),prev=~K(0);int last=-1;bool desc=false;
        U L=0,C=0;int cnt[32]={};
        for(auto a:p){
            K row=a.k&~mask;int q=(a.k&mask)>>(5*j);cnt[q]++;
            if(row!=prev){rows++;L=C=0;prev=row;desc=false;}
            else {
                if(q!=last+1)fail("gap",j,a.k);
                if(desc && C<a.c)fail("valley",j,a.k);
                desc|=C>a.c;
            }
            if(L){
                W n=W(L)*a.c,d=W(C)*C;
                if(n>d)fail("det",j,a.k-(1u<<(5*j)));
                trip++;eq+=n==d;
                int v=cmp(n,d,W(w.l)*w.r,W(w.c)*w.c);
                if(v>0 || (v==0 && C>w.c))w={L,C,a.c,a.k-(1u<<(5*j)),j,pw};
            }
            L=C;C=a.c;last=q;
        }
        if(j<5){
            int pos[32],n=0;for(int i=0;i<32;i++){pos[i]=n;n+=cnt[i];}
            for(auto a:p)b[pos[(a.k&mask)>>(5*j)]++]=a;
            p.swap(b);
        }
    }
}
void dfs(int mask,int d,int n,int others){
    if(n>=3 && others)test(n);
    if(d==6 || n+6-d<3)return;
    while(mask){
        int i=__builtin_ctz(unsigned(mask)),avail=mask&ok[i];mask&=mask-1;
        if(i>=6 && n<3)break;
        int nn=n+(i<6 && !pw[i]);
        pw[i]++;dfs(avail,d+1,nn,others+(i>=6));pw[i]--;
    }
}
void extend(const vector<int>& sp,int k,int added){
    if(k==int(sp.size())){if(added)test(k);return;}
    int maxinc=sp.size()==3?2:1, i=sp[k],base=pw[i];
    for(int inc=0;inc<=maxinc;inc++){pw[i]=base+inc;extend(sp,k+1,added+inc);}
    pw[i]=base;
}
int main(){
    int mode;cin>>mode;
    for(int i=0;i<21;i++){int n;cin>>ok[i]>>n;
        for(int t=0;t<n;t++){K k;U c;cin>>k>>c;H[i].push_back({k,c});}}
    if(!mode)dfs((1<<21)-1,0,0,0);
    else {
        for(auto& u:pw)cin>>u;
        vector<int> sp;for(int i=0;i<6;i++)if(pw[i])sp.push_back(i);
        extend(sp,0,0);
    }
    assert(cin);
    cout<<"S "<<cases<<" "<<terms<<" "<<rows<<" "<<trip<<" "<<eq<<"\n";
    for(int i=3;i<=5;i++)if(best[i].j>=0){
        auto w=best[i];cout<<"B "<<i<<" "<<w.j<<" "<<w.k<<" "<<w.l<<" "<<w.c<<" "<<w.r;
        for(int v:w.w)cout<<" "<<v;cout<<"\n";
    }
}
'''
def unpack(it,pw,j,key):
    T=seeds[it];E,M,_,P=chart(T)
    shift=tuple(sum(n*m[k] for n,m in zip(pw,M)) for k in range(6))
    alpha=tuple(((key>>(5*k))&31)+shift[k] for k in range(6))
    f=[i for i,n in enumerate(pw) for _ in range(n)]
    def half(ff):
        A=Counter({Z:1})
        for i in ff:A=mul(A,P(E[i]))
        return A
    X=half(f[::2]);Y=half(f[1::2])
    if len(X)>len(Y):X,Y=Y,X
    row={}
    for q in range(shift[j],shift[j]+2*len(f)+1):
        a=alpha[:j]+(q,)+alpha[j+1:]
        v=sum(t*Y.get(tuple(x-y for x,y in zip(a,h)),0) for h,t in X.items())
        if v:row[q]=v
    return T,[(e,n) for e,n in zip(E,pw) if n],alpha,row

def run():
    totals=[[0]*5 for _ in range(2)];winners={};best={}
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);(tmp/"scan.cpp").write_text(cpp);exe=str(tmp/"scan")
        subprocess.run(["g++","-O3","-std=c++17",str(tmp/"scan.cpp"),"-o",exe],check=True)
        def scan(it,base):
            E,M,inp,P=chart(seeds[it]);mode=int(base is not None)
            si=f"{mode}\n"+inp+("" if base is None else " ".join(map(str,base))+"\n")
            r=subprocess.run([exe],input=si,text=True,capture_output=True)
            out=r.stdout.splitlines()
            if r.returncode:
                if out and out[-1].startswith("F "):
                    _,kind,j,key,*pw=out[-1].split()
                    print("FAILURE",kind,"direction",j,unpack(it,list(map(int,pw)),int(j),int(key)),flush=True)
                r.check_returncode()
            for k,v in enumerate(out[0].split()[1:]):totals[mode][k]+=int(v)
            records=[]
            for line in out[1:]:
                ns,j,key,l,c,rr,*pw=map(int,line.split()[1:])
                rec=(Fraction(l*rr,c*c),c,it,tuple(pw),j,key,l,rr)
                records.append((ns,rec))
                if (mode,ns) not in best or rec>best[mode,ns]:best[mode,ns]=rec
            return records
        for it,T in enumerate(seeds):
            orb=min(image(T,k,s) for k in range(9) for s in (-1,1))
            for ns,rec in scan(it,None):
                if (orb,ns) not in winners or rec>winners[orb,ns]:winners[orb,ns]=rec
        selected=[(3,rec) for (orb,ns),rec in winners.items() if ns==3]
        assert len(selected)==27
        selected.extend((ns,best[0,ns]) for ns in (4,5))
        print("Marked mixed baseline [products, terms, slices, positive triples, equalities]:",totals[0],flush=True)
        print("Maxima selected:",Counter((ns,rec[0]) for ns,rec in selected),flush=True)
        for k,(ns,rec) in enumerate(selected,1):
            scan(rec[2],rec[3])
            if k%5==0:print("extended",k,"elapsed",round(time.monotonic()-start,1),flush=True)
    assert totals[1][0]==27*26+15+31
    print("Independent grids [products, terms, slices, positive triples, equalities]:",totals[1])
    for (mode,ns),(ratio,c,it,pw,j,key,l,r) in sorted(best.items()):
        T,f,alpha,row=unpack(it,pw,j,key)
        assert [row[alpha[j]+t] for t in (-1,0,1)]==[l,c,r]
        print(("BASE","EXT")[mode],ns,"spokes; ratio",ratio,"ordered seed",T,"product",f,
              "direction",j,"center exponents",alpha,"complete Ptolemy row",sorted(row.items()),flush=True)
run()
```
