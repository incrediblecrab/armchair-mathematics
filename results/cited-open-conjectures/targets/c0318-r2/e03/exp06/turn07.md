```python
from math import comb, prod
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

@cache
def C(d):
    return comb(2*d,d)//(d+1)

def instance(p,marked,complete):
    q=4
    old=[]; blocks={}
    n=0
    for i in range(8):
        old.append(n)
        k=p if i==0 else q if i==4 else 0
        blocks[i]=list(range(n+1,n+1+k))
        n+=k+1
    ends=lambda b:sorted({b[0],b[-1]})
    L,R=ends(blocks[0]),ends(blocks[4])
    V=[old[i] for i in (0,1,4,5)]
    D=[(old[(i-1)%8],old[(i+1)%8]) for i in range(8)]
    if complete:
        D.extend((a,b) for i,a in enumerate(V) for b in V[i+1:])
    D.extend(((a-1)%n,(a+1)%n) for a in L+R+(V if marked else []))
    D.extend((a,b) for a in L for b in R)
    D=list(dict.fromkeys(tuple(sorted(e)) for e in D))
    assert all(1<b-a<n-1 for a,b in D)
    h=blocks[4][1]
    H=n-2; P=[]
    for d in range(H+1):
        poly=[1]
        for i in range(1,H+1):
            a,b=(4*i-2,4) if i<=d else (i+1,1)
            poly=[a*x+b*y for x,y in zip(poly+[0],[0]+poly)]
        P.append(poly)
    W={}
    def rec(s,start,faces):
        fixed=1; grow=None
        for f in faces:
            if h in f and h+1 in f:
                assert grow is None
                grow=len(f)-2
            else:
                fixed*=C(len(f)-2)
        W[s]=[fixed*x for x in P[grow]]
        for j in range(start,len(D)):
            a,b=D[j]
            for i,f in enumerate(faces):
                if a in f and b in f:
                    u,v=sorted((f.index(a),f.index(b)))
                    l,r=f[u:v+1],f[v:]+f[:u+1]
                    assert min(len(l),len(r))>=3
                    rec(s|1<<j,j+1,faces[:i]+faces[i+1:]+[l,r])
                    break
    rec(0,0,[tuple(range(n))])
    for j in range(len(D)):
        bit=1<<j
        for s,w in W.items():
            if s&bit:
                W[s^bit]=[a-b for a,b in zip(W[s^bit],w)]
    assert list(map(sum,zip(*W.values())))==P[H]
    assert all(w[0]>=0 for w in W.values())
    return n,D,h,{s:w for s,w in W.items() if s.bit_count()>=2 and any(w)},P[H-1]

# One branch tree handles all coefficients. Each disjoint-mask bin costs its
# largest weight in each coordinate separately. For a chosen trace {a,b}
# use a second bound: match disjoint a-only and b-only masks fractionally.
source=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using B=vector<U>;
using V=array<I,24>;
int N,K,Z;
I S,nodes=0,pairs_solved=0;
vector<int> m,pop;
vector<V> w;
vector<B> adj,lv;
vector<int> path;
chrono::steady_clock::time_point deadline;
void tick(){if(chrono::steady_clock::now()>=deadline)throw 1;}
int first(U b){return __builtin_ctzll(b);}
int cnt(U b){return __builtin_popcountll(b);}
bool cover(const B& pool,const V& room){
    V left=room;
    B unc=pool, av(Z);
    int base=0;
    for(;;){
        while(base<Z&&!unc[base])++base;
        if(base==Z)return true;
        copy(unc.begin()+base,unc.end(),av.begin()+base);
        V cost{};
        for(int z=base;z<Z;){
            if(!av[z]){++z;continue;}
            int i=64*z+first(av[z]);
            unc[z]^=U(1)<<(i%64);
            for(int j=0;j<K;++j)cost[j]=max(cost[j],w[i][j]);
            for(int k=z;k<Z;++k)av[k]&=~adj[i][k];
        }
        for(int j=0;j<K;++j)if((left[j]-=cost[j])<0)return false;
    }
}
bool bip(const B& pool,const V& room,int pivot){
    int a=pivot&-pivot,b=pivot^a;
    vector<int>L,R;
    V sum{};
    for(int z=0;z<Z;++z)for(U x=pool[z];x;x&=x-1){
        int i=z*64+first(x),v=m[i]&pivot;
        if(!v)abort();
        if(v==a)L.push_back(i);else if(v==b)R.push_back(i);
        for(int j=0;j<K;++j)sum[j]+=w[i][j];
    }
    if(L.size()>R.size())swap(L,R);
    sort(L.begin(),L.end(),[](int a,int b){return pop[a]!=pop[b]?pop[a]>pop[b]:a<b;});
    for(int j=0;j<K;++j){
        I need=sum[j]-room[j];
        if(need<=0)continue;
        B avail(Z);vector<I> rem(N);
        for(int i:R)if((rem[i]=w[i][j])>0)avail[i/64]|=U(1)<<(i%64);
        for(int i:L){
            I left=w[i][j];
            for(int z=0;left&&z<Z;++z){
                U x=avail[z]&~adj[i][z];
                while(left&&x){
                    int k=64*z+first(x);
                    I amount=min(left,rem[k]);
                    left-=amount;rem[k]-=amount;need-=amount;
                    if(!rem[k])avail[z]&=~(U(1)<<(k%64));
                    if(need<=0)break;
                    x&=x-1;
                }
                if(need<=0)break;
            }
            if(need<=0)break;
        }
        if(need>0)return false;
    }
    return true;
}
bool go(B pool,const V& room,int last){
    if((++nodes&255)==0)tick();
    for(int j=0;j<K;++j)if(room[j]<0)return true;
    if(last>=0&&pop[last]==2&&bip(pool,room,m[last])){++pairs_solved;return false;}
    if(cover(pool,room))return false;
    int removed=0;
    for(const B& level:lv){
        if(removed>=12){if(cover(pool,room))return false;removed=0;}
        for(int z=0;z<Z;++z)for(U x=pool[z]&level[z];x;x&=x-1){
            int i=64*z+first(x);
            pool[z]^=U(1)<<(i%64);++removed;
            B child(Z);
            for(int k=0;k<Z;++k)child[k]=pool[k]&adj[i][k];
            V r=room;
            for(int j=0;j<K;++j)r[j]-=w[i][j];
            path.push_back(i);
            if(go(move(child),r,i))return true;
            path.pop_back();
        }
    }
    return false;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int ms;cin>>N>>K>>S>>ms;if(K>24)return 2;
    Z=(N+63)/64;w.resize(N);m.resize(N);pop.resize(N);
    lv.assign(32,B(Z));adj.assign(N,B(Z));B root(Z);
    for(int i=0;i<N;++i){
        cin>>m[i];for(int j=0;j<K;++j)cin>>w[i][j];
        pop[i]=cnt(m[i]);
        lv[pop[i]][i/64]|=U(1)<<(i%64);root[i/64]|=U(1)<<(i%64);
    }
    for(int i=0;i<N;++i)for(int k=0;k<N;++k)if(m[i]&m[k])adj[i][k/64]|=U(1)<<(k%64);
    V r{};r.fill(S);deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    try{
        if(go(root,r,-1)){cout<<"excess ";for(int i:path)cout<<m[i]<<" ";}
        else cout<<"pass ";
    }catch(int){cout<<"timeout ";}
    cout<<"\n"<<nodes<<" "<<pairs_solved<<"\n";
}
'''

def positive(diff):
    from sympy import Poly, Rational, symbols
    f=Poly.from_list(diff[::-1],symbols('t'),domain='ZZ')
    if f.is_zero:return None
    points={0}
    for (a,b),_ in f.intervals(eps=Rational(1,2)):
        points.update(t for t in range(int(a//1)-1,int(b//1)+3) if t>=0)
    return next((t for t in sorted(points) if f.eval(t)>0),None)

def run(exe,p,marked,complete,budget):
    start=monotonic()
    n,D,h,W,T=instance(p,marked,complete)
    S=1<<40
    rows=[(s,[max(0,(S*x+y-1)//y) for x,y in zip(w,T)]) for s,w in W.items()]
    rows.sort(key=lambda r:(-sum(r[1]),r[0]))
    assert len(rows)*max(max(v) for _,v in rows)<2**62
    text=f'{len(rows)} {len(T)} {S} {max(100,int(1000*(budget-monotonic()+start)))}\n'
    text+=''.join(f'{s} '+ ' '.join(map(str,v))+'\n' for s,v in rows)
    out=subprocess.run([exe],input=text,text=True,capture_output=True,check=True).stdout.splitlines()
    result=out[0].split()
    print("p,marked-ears,marked-complete",p,marked,complete,"q>=4; base n",n,
          "D",len(D),"nonsingleton traces",len(rows),"coefficients",len(T),
          "result",result[0],"nodes / pair bounds",out[1],
          "seconds",round(monotonic()-start,2),flush=True)
    if result[0]=='excess':
        F=list(map(int,result[1:]))
        assert all(a&b for i,a in enumerate(F) for b in F[:i])
        diff=[sum(W[s][j] for s in F)-y for j,y in enumerate(T)]
        t=positive(diff)
        if t is not None:
            v=sum(x*t**j for j,x in enumerate(diff))*C(t)
            den=prod(t+i+1 for i in range(1,n-1))
            assert v>0 and v%den==0
            print("COUNTEREXAMPLE base n,D,stretch",n,D,(h,h+1),
                  "p,q,n",p,4+t,n+t,"masks",F,"family",C(n+t-3)+v//den,
                  "star",C(n+t-3),flush=True)
            return True
        print("Witness for the upper envelope only; exact gain never positive.",flush=True)
    return False

with TemporaryDirectory() as td:
    path=Path(td)
    (path/'solver.cc').write_text(source)
    subprocess.run(['c++','-std=c++17','-O3',str(path/'solver.cc'),'-o',str(path/'solver')],check=True)
    begin=monotonic()
    for p,marked,complete,budget in [
        (1,False,True,24),(1,True,True,60),(2,False,True,52),
        (2,False,False,18),(3,False,False,18),(4,False,False,18),
        (5,False,False,18),(6,False,False,18),(2,True,True,35),
        (3,False,True,28),(4,False,True,22),(5,False,True,22),(6,False,True,22)
    ]:
        remaining=275-(monotonic()-begin)
        if remaining<8:break
        if run(str(path/'solver'),p,marked,complete,min(budget,remaining-2)):break
```
