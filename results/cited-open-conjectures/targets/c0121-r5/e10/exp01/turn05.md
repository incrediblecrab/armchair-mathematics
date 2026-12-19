```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess, tempfile, time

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
Ts=set(tri(0,8))
faces={s for T in Ts for k in range(7) for s in combinations(T,k)}
nm=sum(comb(6,len(s)) for s in faces)
print("Labelled baseline monomials, seed/product pairs:",nm,len(Ts)*nm,flush=True)
def image(T,k,sg):
    return tuple(sorted(edge((k+sg*a)%9,(k+sg*b)%9) for a,b in T))
seeds=[tuple(e for e in T if e!=(0,7))+((0,7),)
       for T in sorted(Ts) if (0,7) in T and T<=image(T,7,-1)]
assert len(seeds)==66
Z=(0,)*6
unit=[tuple(int(i==j) for i in range(6)) for j in range(6)]
def mul(A,B):
    C=Counter()
    for a,v in A.items():
        for b,w in B.items():C[tuple(x+y for x,y in zip(a,b))]+=v*w
    return C
@cache
def data(T):
    basis=dict(zip(T,unit))
    @cache
    def P(e):
        if e in bd:return Counter({Z:1})
        if e in basis:return Counter({basis[e]:1})
        a,b=e;c,d=next(t for t in (T[-1],)+T[:-1] if cross(e,t))
        A=mul(P(edge(a,c)),P(edge(b,d)))+mul(P(edge(a,d)),P(edge(b,c)))
        return Counter({tuple(x-y for x,y in zip(v,basis[c,d])):w for v,w in A.items()})
    E=[(u,8) for u in range(1,7)]+[e for e in diag if 8 not in e and e not in T]
    assert len(set(E))==21
    A=[];M=[];lines=[]
    for i,e in enumerate(E):
        U=P(e);m=tuple(map(min,zip(*U)));M.append(m)
        assert all(0<=x-y<=2 for v in U for x,y in zip(v,m))
        H={sum((x-y)<<(5*k) for k,(x,y) in enumerate(zip(v,m))):w for v,w in U.items()}
        assert len(H)==len(U) and sum(U.values())<=21
        A.append(H)
        mask=sum(1<<j for j,f in enumerate(E) if j>=i and not cross(e,f))
        lines.append(" ".join(map(str,[mask,len(H)]+[x for h,w in H.items() for x in (h,w)])))
    return E,A,M,"\n".join(lines)+"\n"

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using U=uint64_t;using W=__uint128_t;using Q=boost::multiprecision::uint256_t;
using Key=uint32_t;
struct Term{Key k;U c;};
vector<Term> H[21],p,b;vector<int> slots;
array<int,21> pw{},bestpw{};int ok[21];
U cases=0,terms=0,rows=0,trip=0,equal_=0;
U bl=0,bc=1,br=0;Key bk=0;int bj=-1;
int cmp(W a,W b,W c,W d){
    if(((a|b|c|d)>>64)==0){W l=a*d,r=b*c;return (l>r)-(l<r);}
    auto l=Q(a)*Q(d),r=Q(b)*Q(c);return (l>r)-(l<r);
}
uint32_t mix(uint32_t x){x^=x>>16;x*=0x7feb352d;x^=x>>15;x*=0x846ca68b;x^=x>>16;return x;}
void multiply(int i){
    size_t s=2;while(s<2*p.size()*H[i].size())s*=2;
    slots.assign(s,0);b.clear();
    for(auto a:p)for(auto f:H[i]){
        Key k=a.k+f.k;unsigned v=mix(k)&(s-1);
        while(slots[v] && b[slots[v]-1].k!=k)v=(v+1)&(s-1);
        if(slots[v])b[slots[v]-1].c+=a.c*f.c;
        else {slots[v]=b.size()+1;b.push_back({k,a.c*f.c});}
    }
    p.swap(b);
}
void fail(const char*t,int j,Key k){
    cout<<"F "<<t<<" "<<j<<" "<<k;for(auto u:pw)cout<<" "<<u;cout<<endl;exit(2);
}
void test(){
    vector<int> f;
    for(int i=0;i<21;i++)for(int t=0;t<pw[i];t++)f.push_back(i);
    if(f.size()>12)exit(4);
    sort(f.begin(),f.end(),[](int i,int j){return H[i].size()<H[j].size();});
    p={{0,1}};for(int i:f)multiply(i);
    sort(p.begin(),p.end(),[](auto a,auto b){return a.k<b.k;});
    cases++;terms+=p.size();b.resize(p.size());
    for(int j=0;j<6;j++){
        Key mask=31u<<(5*j),prev=~Key(0);int last=-1;bool desc=false;
        U L=0,C=0;int cnt[32]={};
        for(auto a:p){
            Key row=a.k&~mask;int q=(a.k&mask)>>(5*j);cnt[q]++;
            if(row!=prev){rows++;L=C=0;prev=row;desc=false;}
            else {
                if(q!=last+1)fail("gap",j,a.k);
                if(desc && C<a.c)fail("valley",j,a.k);
                desc|=C>a.c;
            }
            if(L){
                W n=W(L)*a.c,d=W(C)*C;
                if(n>d)fail("det",j,a.k-(1u<<(5*j)));
                trip++;equal_+=n==d;
                int v=cmp(n,d,W(bl)*br,W(bc)*bc);
                if(v>0 || (v==0 && C>bc)){
                    bl=L;bc=C;br=a.c;bj=j;bk=a.k-(1u<<(5*j));bestpw=pw;
                }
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
    if(n==3 && others)test();
    if(d==6 || n+(6-d)<3)return;
    while(mask){
        int i=__builtin_ctz(unsigned(mask)),avail=mask&ok[i];mask&=mask-1;
        if(i>=6 && n<3)break;
        int nn=n+(i<6 && !pw[i]);if(nn>3)continue;
        pw[i]++;dfs(avail,d+1,nn,others+(i>=6));pw[i]--;
    }
}
int main(){
    int mode;cin>>mode;
    for(int i=0;i<21;i++){int n;cin>>ok[i]>>n;
        for(int t=0;t<n;t++){Key k;U c;cin>>k>>c;H[i].push_back({k,c});}}
    if(!mode)dfs((1<<21)-1,0,0,0);
    else {
        for(auto& u:pw)cin>>u;
        vector<int> sp;for(int i=0;i<6;i++)if(pw[i])sp.push_back(i);
        if(sp.size()!=3)return 5;
        auto base=pw;
        for(int a=0;a<=2;a++)for(int b=0;b<=2;b++)for(int c=0;c<=2;c++)if(a+b+c){
            pw=base;pw[sp[0]]+=a;pw[sp[1]]+=b;pw[sp[2]]+=c;test();
        }
    }
    cout<<"S "<<cases<<" "<<terms<<" "<<rows<<" "<<trip<<" "<<equal_<<"\n";
    cout<<"B "<<bj<<" "<<bk<<" "<<bl<<" "<<bc<<" "<<br;
    for(int v:bestpw)cout<<" "<<v;cout<<"\n";
}
'''
def run():
    totals=[[0]*5 for _ in range(2)];winners={};best=[None,None]
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);(tmp/"mixed.cpp").write_text(cpp)
        exe=str(tmp/"mixed")
        subprocess.run(["g++","-O3","-std=c++17",str(tmp/"mixed.cpp"),"-o",exe],check=True)
        def scan(it,base):
            T=seeds[it];E,A,M,inp=data(T);mode=int(base is not None)
            si=f"{mode}\n"+inp+("" if base is None else " ".join(map(str,base))+"\n")
            result=subprocess.run([exe],input=si,capture_output=True,text=True)
            out=result.stdout.strip().splitlines()
            if result.returncode:
                print("Failure or error:",T,E,out,result.stderr,flush=True);result.check_returncode()
            _,*counts=out[0].split()
            for k,v in enumerate(counts):totals[mode][k]+=int(v)
            _,*a=out[1].split();j,key,l,c,r,*pw=map(int,a)
            assert j>=0
            rec=(Fraction(l*r,c*c),c,it,tuple(pw),j,key,l,r)
            if best[mode] is None or rec>best[mode]:best[mode]=rec
            return rec
        for it,T in enumerate(seeds):
            rec=scan(it,None)
            orb=min(image(T,k,s) for k in range(9) for s in (-1,1))
            if orb not in winners or rec>winners[orb]:winners[orb]=rec
        assert len(winners)==27
        print("Marked mixed baseline totals:",totals[0],flush=True)
        print("Selected maxima by unmarked seed orbit:",Counter(rec[0] for rec in winners.values()),flush=True)
        for k,rec in enumerate(sorted(winners.values(),reverse=True),1):
            scan(rec[2],rec[3])
            if k%5==0:print("extended",k,"elapsed",round(time.monotonic()-start,1),flush=True)
    print("Mixed grid extension totals [products, terms, slices, positive triples, equalities]:",totals[1])
    for mode,(ratio,c,it,pw,j,key,l,r) in enumerate(best):
        T=seeds[it];E,A,M,_=data(T)
        f=[i for i,n in enumerate(pw) for _ in range(n)]
        shift=tuple(sum(M[i][k] for i in f) for k in range(6))
        alpha=tuple(((key>>(5*k))&31)+shift[k] for k in range(6))
        def part(ff):
            V={0:1}
            for i in ff:
                W=Counter()
                for s,t in V.items():
                    for h,v in A[i].items():W[s+h]+=t*v
                V=W
            return V
        mid=len(f)//2;X,Y=part(f[:mid]),part(f[mid:])
        basekey=key & ~(31<<(5*j))
        row=[]
        for q in range(2*len(f)+1):
            target=basekey+(q<<(5*j));v=sum(t*Y.get(target-s,0) for s,t in X.items())
            if v:row.append((q+shift[j],v))
        assert [dict(row)[alpha[j]+t] for t in (-1,0,1)]==[l,c,r]
        print(("BASE","EXT")[mode],"ratio",ratio,"ordered seed",T,
              "product",[(e,n) for e,n in zip(E,pw) if n],"direction",j,
              "center exponents",alpha,"complete row",row,flush=True)
run()
```
