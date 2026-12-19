```python
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

T = list(combinations(range(1, 10), 3))
I = {t:i for i,t in enumerate(T)}
B = [1 << i for i in range(84)]
L = [sum(1 << x for x in t) for t in T]
N = [sum(B[j] for j in range(84) if not l & L[j]) for l in L]
a,b = I[(1,2,3)],I[(4,5,6)]
U = (1 << 84)-1
W = U & ~(N[a]|N[b]|B[a]|B[b])

def bits(h):
    while h:
        x = h & -h
        yield x.bit_length()-1
        h ^= x

def holes(h):
    def go(s,v,free,p):
        opts = free & N[v]
        if len(p)>=3:
            for w in bits(opts & N[s]):
                if w>p[1]:
                    yield p+(w,)
        if len(p)<5:
            for w in bits(opts & ~N[s]):
                yield from go(s,w,free & ~N[v] & ~B[w],p+(w,))
    for s in bits(h):
        higher = h & ~((B[s]<<1)-1)
        for v in bits(higher & N[s]):
            yield from go(s,v,higher & ~B[v],(s,v))

cycles = {sum(B[i] for i in p):p for p in holes(W)}
group = []
for p,q,r in product(permutations((1,2,3)),permutations((4,5,6)),permutations((7,8,9))):
    for g in [(0,)+p+q+r,(0,)+q+p+r]:
        group.append([B[I[tuple(sorted(g[x] for x in t))]] for t in T])
outer = []
unseen = set(cycles)
while unseen:
    h = min(unseen)
    p = cycles[h]
    orb = {sum(g[i] for i in p) for g in group}
    assert orb <= unseen
    unseen -= orb
    outer.append((len(p),len(orb),(a,b)+p))
outer.sort()
print("fixed-edge exterior (order, orbits, labelled holes):",
      [(k,sum(t==k for t,_,_ in outer),sum(w for t,w,_ in outer if t==k))
       for k in (4,5,6)],flush=True)

# Independent search: no SAT, no rim-domain formula, no precomputed P6 clauses.
# F is mandatory, H is possible. Each split partitions the extensions of F.
source = r'''
#include <algorithm>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using M = __uint128_t;
M B[84],N[84],D[84],U;
int labels[84];
int pop(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
int take(M &m){
    uint64_t l=m;
    int i=l?__builtin_ctzll(l):64+__builtin_ctzll((uint64_t)(m>>64));
    m &= m-1;
    return i;
}
M hood(M m){M t=m;while(m)t|=N[take(m)];return t;}
bool path(int v,M free,int k){
    M q=N[v]&free;
    if(k==5)return q!=0;
    M next=free&~D[v];
    while(q)if(path(take(q),next,k+1))return true;
    return false;
}
bool p6(M h){
    if(pop(h)<6)return false;
    M t=h;
    while(t){int v=take(t);if(path(v,h&~B[v],1))return true;}
    return false;
}
M cycle(int s,int v,M free,M used,int k){
    M opts=free&N[v];
    if(k>=3){
        M end=opts&N[s];
        if(end)return used|B[take(end)];
    }
    if(k<5){
        opts &= ~N[s];
        M next=free&~D[v];
        while(opts){
            int w=take(opts);
            M ret=cycle(s,w,next,used|B[w],k+1);
            if(ret)return ret;
        }
    }
    return 0;
}
M hole(M h){
    if(pop(h)<4)return 0;
    while(h){
        int s=take(h);
        M q=N[s]&h;
        while(q){
            int v=take(q);
            M ret=cycle(s,v,h&~B[v],B[s]|B[v],2);
            if(ret)return ret;
        }
    }
    return 0;
}

long long nodes,distdead,pairdead,domdead,games;
bool timed,hit;
chrono::steady_clock::time_point deadline;

bool game(M F){
    vector<int> v;
    for(M t=F;t;)v.push_back(take(t));
    int n=v.size(),n3=n*n*n;
    vector<vector<int>> near(n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(D[v[i]]&B[v[j]])near[i].push_back(j);
    vector<M> S(n3),Z(n3),Y(n3);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)
        S[(i*n+j)*n+k]=F&~(D[v[i]]|D[v[j]]|D[v[k]]);
    for(;;){
        for(int t=0;t<n3;t++)Z[t]=hood(S[t])&F;
        for(int step: {1,n,n*n}){
            for(int t=0;t<n3;t++){
                int k=(t/step)%n;
                M m=F;
                for(int j:near[k])m &= Z[t+(j-k)*step];
                Y[t]=m;
            }
            Y.swap(Z);
        }
        bool changed=false;
        for(int t=0;t<n3;t++){
            M m=S[t]&Z[t];
            if(S[t]!=m)changed=true;
            S[t]=m;
        }
        if(!changed)break;
    }
    return all_of(S.begin(),S.end(),[](M m){return m!=0;});
}

void dfs(M F,M H){
    if(timed||hit)return;
    nodes++;
    if(chrono::steady_clock::now()>=deadline){timed=true;return;}
    // An induced P6 cannot disappear when more host vertices are selected.
    M optional=H&~F;
    while(optional){int v=take(optional);if(p6(F|B[v]))H &= ~B[v];}
    // Every selected pair has distance <=4 in every connected P6-free solution.
    M old;
    do{
        old=H;
        for(M t=F;t;){
            M z=B[take(t)];
            for(int s=0;s<4;s++)z=hood(z)&H;
            if(F&~z){distdead++;return;}
            H &= z;
        }
    }while(old!=H);

    M best=0;
    int bound=85;
    auto require=[&](M z){int k=pop(z);if(k<bound){best=z;bound=k;}};
    // Connect each component of the mandatory set to the other components.
    M unseen=F;
    while(unseen){
        M c=B[take(unseen)],prev;
        do{prev=c;c=hood(c)&F;}while(c!=prev);
        unseen &= ~c;
        if(c!=F)require(hood(c)&H&~F);
    }
    if(bound==0){distdead++;return;}

    for(M x=F;x;){
        int i=take(x);
        for(M y=x;y;){
            int j=take(y);
            M rem=H&~(D[i]|D[j]);
            // If no hole is already forced, build a hitting set of optional
            // vertices for all C4--C6s in this residual host. Some hit is required.
            if(!hole(rem&F)){
                M cut=0;
                for(int cnt=0;cnt<bound;cnt++){
                    M w=hole(rem&~cut);
                    if(!w){require(cut);break;}
                    M can=w&~F;
                    if(!can)abort();
                    int choice=-1,score=-1;
                    while(can){
                        int q=take(can),deg=pop(N[q]&rem&~cut);
                        if(deg>score){score=deg;choice=q;}
                    }
                    cut |= B[choice];
                }
                if(bound==0){pairdead++;return;}
            }
            for(M z=y;z;){
                int k=take(z);
                M safe=rem&~D[k];
                if(!(safe&F))require(safe);
                if(bound==0){domdead++;return;}
            }
        }
    }
    if(bound==85){
        games++;
        if(game(F)){
            cout<<"HIT";
            for(M t=F;t;)cout<<" "<<take(t);
            cout<<endl;
            hit=true;return;
        }
        best=H&~F; // Do not discard proper supersets after a cop win.
    }
    while(best&&!hit&&!timed){
        int v=take(best);
        dfs(F|B[v],H);
        H &= ~B[v];
    }
}
int main(){
    for(int i=0;i<84;i++){cin>>labels[i];B[i]=M(1)<<i;U|=B[i];}
    for(int i=0;i<84;i++){
        for(int j=0;j<84;j++)if(!(labels[i]&labels[j]))N[i]|=B[j];
        D[i]=N[i]|B[i];
    }
    int id,ms,k;
    while(cin>>id>>ms>>k){
        M F=0;
        for(int j=0;j<k;j++){int x;cin>>x;F|=B[x];}
        if(p6(F))abort();
        nodes=distdead=pairdead=domdead=games=0;timed=hit=false;
        deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
        dfs(F,U);
        cout<<id<<" "<<(!timed&&!hit)<<" "<<nodes<<" "<<distdead<<" "
            <<pairdead<<" "<<domdead<<" "<<games<<endl;
        if(hit)return 0;
    }
}
'''
rim = [(0,64,25,38,55,82),(0,64,4,52,21,80),(0,64,4,52,2,80),
       (0,64,4,52,18,72),(0,64,4,49,23,72),(0,64,25,28,18,72),
       (0,64,4,52,2,72),(0,64,4,52,21,71),(0,64,4,52,18,71),
       (0,64,25,28,18,71),(0,64,4,49,3,71),(0,64,4,49,3,65)]
with TemporaryDirectory() as tmp:
    f=Path(tmp)/"s.cpp"
    f.write_text(source)
    exe=str(Path(tmp)/"check")
    subprocess.run(["g++","-O3","-std=c++17",str(f),"-o",exe],check=True)
    def run(jobs):
        inp=" ".join(map(str,L))+"\n"+"".join(
            " ".join(map(str,(idx,ms,len(p),*p)))+"\n" for idx,ms,p in jobs)
        out=subprocess.run([exe],input=inp,text=True,capture_output=True,check=True)
        if "HIT" in out.stdout:
            print(out.stdout,flush=True)
            return []
        rows=[list(map(int,row.split())) for row in out.stdout.splitlines()]
        assert len(rows)==len(jobs)
        return rows
    print("C6-rooted independent search [id, exhausted, nodes, distance, pair, domination, games]:",
          run([(i,5000,p) for i,p in enumerate(rim)]),flush=True)
    rows=run([(i,1900,p) for i,(_,_,p) in enumerate(outer)])
    for k in (4,5,6):
        rr=[r for r in rows if outer[r[0]][0]==k]
        print("direct fixed-edge + C%d"%k,"exhausted / total",sum(r[1] for r in rr),len(rr),
              "sums [nodes,distance,pair,domination,games]",[sum(r[c] for r in rr) for c in range(2,7)],
              "unfinished",[(r[0],r[2]) for r in rr if not r[1]],flush=True)
```
