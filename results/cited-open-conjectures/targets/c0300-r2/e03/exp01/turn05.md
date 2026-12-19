```python
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The root edge is absent from a network. Keep its two ends ordered so
# substitutions include both orientations, even without a pole-swapping symmetry.
def rooted_code(rot, a, j, step):
    order = [a]
    label = {a: 0}
    starts = [j]
    out = bytearray()
    for i, v in enumerate(order):
        row = rot[v]
        d = len(row)
        out.append(d)
        for k in range(d):
            w = row[(starts[i] + step*k) % d]
            if w not in label:
                label[w] = len(order)
                order.append(w)
                starts.append(rot[w].index(v))
            out.append(label[w])
    return bytes(out)

def rotation(f, m):
    succ = [{} for _ in range(m)]
    for x, y, z in f:
        succ[x][y] = z
        succ[y][z] = x
        succ[z][x] = y
    rot = []
    for s in succ:
        row = [next(iter(s))]
        while len(row) < len(s):
            row.append(s[row[-1]])
        assert s[row[-1]] == row[0]
        rot.append(row)
    return rot

def unrooted_code(rot):
    md = min(map(len, rot))
    darts = [(a, j) for a, row in enumerate(rot) if len(row) == md
             for j in range(md)]
    nd = min(len(rot[rot[a][j]]) for a, j in darts)
    return min(rooted_code(rot, a, j, s) for a, j in darts
               if len(rot[rot[a][j]]) == nd for s in (1, -1))

def triangles(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return tuple(frozenset(((a,b), (a,c), (b,c)))
                 for a, b in edges for c in adj[a] & adj[b] if b < c)

def skeletons():
    level = [((0,1,2), (0,3,1), (0,2,3), (1,3,2))]
    roots = defaultdict(list)
    for m, expected in zip(range(4,12), (1,1,2,5,14,50,233,1249)):
        assert len(level) == expected
        n = 2*m-4
        nxt = {}
        for f in level:
            sides = defaultdict(list)
            for i, t in enumerate(f):
                for j in range(3):
                    sides[tuple(sorted((t[j],t[(j+1)%3])))].append(i)
            dual = [[next(z for z in sides[tuple(sorted((t[j],t[(j+1)%3])))] if z != i)
                     for j in range(3)] for i,t in enumerate(f)]
            ed = tuple((a,b) for a,row in enumerate(dual) for b in row if a<b)
            tr = triangles(n, ed)
            seen = set()
            for a,row in enumerate(dual):
                for j,b in enumerate(row):
                    # At order >14 only unexpanded skeletons can be used.
                    if n>14 and any(tuple(sorted((a,b))) not in t for t in tr):
                        continue
                    key = min(rooted_code(dual,a,j,1), rooted_code(dual,a,j,-1))
                    if key in seen:
                        continue
                    seen.add(key)
                    assert len(key)==4*n and key[1]==1
                    edges = tuple((i,h) for i in range(n) for h in key[4*i+1:4*i+4]
                                  if i<h and (i,h)!=(0,1))
                    roots[n].append((edges,triangles(n,edges)))
            if m==11:
                continue
            r = rotation(f,m)
            for v, row in enumerate(r):
                d = len(row)
                for j in range(d):
                    for k in range(1,min(3,d//2)+1):
                        a,b = row[j],row[(j+k)%d]
                        if any(len(r[x])+(x==a or x==b)<k+2 for x in range(m) if x!=v):
                            continue
                        moved = {row[(j+h)%d] for h in range(k)}
                        faces = tuple(tuple(m if t[h]==v and t[(h+1)%3] in moved else t[h]
                                            for h in range(3)) for t in f) + ((v,a,m),(v,m,b))
                        nxt.setdefault(unrooted_code(rotation(faces,m+1)),faces)
        level = list(nxt.values())
        print("Polyhedral skeleton order",n,"cores",expected,"retained oriented roots",
              len(roots[n]),flush=True)
    return roots

solver = r'''
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint64_t;
using D=array<U,24>;
unsigned adj[24]; int n,idx[256],mask[56],nodes;
U allow[56], full=(U(1)<<56)-1;
int pc(U x){return __builtin_popcountll(x);}
int bit(U x){return __builtin_ctzll(x);}
bool prop(D& d,unsigned todo){
    while(todo){
        int i=bit(todo);todo&=todo-1;
        U m=d[i],a=0;if(pc(m)>10)continue;
        while(m){a|=allow[bit(m)];m&=m-1;}
        for(unsigned s=adj[i];s;s&=s-1){
            int j=bit(s); U t=d[j]&a;
            if(!t)return false;
            if(t!=d[j]){d[j]=t;todo|=1u<<j;}
        }
    }
    return true;
}
bool solve(D& d){
    if(++nodes>1500)return false;
    int v=-1,best=100000;
    for(int i=0;i<n;i++){
        int k=pc(d[i]);if(k<2)continue;
        int score=k*128;
        for(unsigned s=adj[i];s;s&=s-1){
            int p=pc(d[bit(s)]);if(p>1)score-=20-min(p,18);
        }
        if(score<best){best=score;v=i;}
    }
    if(v<0)return true;
    for(U c=d[v];c&&nodes<=1500;c&=c-1){
        D e=d;e[v]=c&-c;
        if(prop(e,1u<<v)&&solve(e)){d=e;return true;}
    }
    return false;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int h=0;
    for(int m=0;m<256;m++)if(pc(m)==3){idx[m]=h;mask[h++]=m;}
    for(int i=0;i<56;i++)for(int j=0;j<56;j++)if(!(mask[i]&mask[j]))allow[i]|=U(1)<<j;
    int u,v,mode,tot[23][2]{},ok[23][3]{},bad=0;bool example=false;
    while(cin>>n>>u>>v>>mode){
        assert(u!=v&&n<=22);
        for(int i=0;i<n;i++)cin>>adj[i];
        for(int i=0;i<n;i++){
            assert(pc(adj[i])==3-(i==u||i==v)&&!(adj[i]&(1u<<i)));
            for(unsigned s=adj[i];s;s&=s-1){
                int j=bit(s);assert((adj[j]&(1u<<i))&&!(adj[i]&adj[j]));
            }
        }
        assert(!(adj[u]&(1u<<v)));
        tot[n][mode]++;
        bool done=false;
        for(int x=(mode?0:1);x<=(mode?0:2);x++){
            D d;d.fill(full);d[u]=U(1)<<idx[7];d[v]=U(1)<<idx[x==0?56:x==1?25:11];
            nodes=0;
            if(!prop(d,(1u<<u)|(1u<<v))||!solve(d))continue;
            int ticket[8]{};
            for(int i=0;i<n;i++){
                assert(pc(d[i])==1);int m=mask[bit(d[i])];
                assert(pc(m)==3);
                for(unsigned s=adj[i];s;s&=s-1)assert(!(m&mask[bit(d[bit(s)])]));
                for(int l=0;l<8;l++)if(m&(1<<l))ticket[l]|=1<<i;
            }
            int overlap=0;
            for(int t:ticket)overlap+=((t>>u)&1)&&((t>>v)&1);
            assert(overlap==x);ok[n][x]++;done=true;
            if(!example&&n==22&&!mode){
                cout<<"Example: patch adjacency masks (hex)";
                for(int i=0;i<n;i++)cout<<" "<<hex<<adj[i];
                cout<<dec<<"; ports "<<u<<" "<<v<<"; eight tickets";
                for(int t:ticket)cout<<" "<<hex<<t;cout<<dec<<endl;example=true;
            }
            break;
        }
        if(!done){
            ++bad;
            if(bad<=100){
                cout<<"PENDING n,u,v,mode "<<n<<" "<<u<<" "<<v<<" "<<mode<<" adj";
                for(int i=0;i<n;i++)cout<<" "<<adj[i];cout<<endl;
            }
        }
    }
    for(int k=4;k<=22;k+=2)cout<<"n="<<k<<" nonpoly deletion records="<<tot[k][0]
        <<" x=1/8:"<<ok[k][1]<<" x=1/4:"<<ok[k][2]<<" small intact-core tests="
        <<tot[k][1]<<" x=0:"<<ok[k][0]<<endl;
    cout<<"Total unresolved records "<<bad<<endl;
}
'''

roots = skeletons()
# Series, parallel, and polyhedral substitution for rooted bridgeless cubic
# graphs. No internal triangle or double edge can disappear in a later
# substitution. The smallest admissible non-wire network has 8 vertices.
pool = defaultdict(list)
types = Counter()
with TemporaryDirectory(prefix="ht-net-",dir=".") as name:
    p = Path(name).resolve()
    (p/"solve.cpp").write_text(solver)
    subprocess.run(["c++","-O3","-std=c++17","solve.cpp","-o","solve"],
                   check=True,cwd=p,timeout=30)
    def shifted(E,s):
        return tuple((a+s,b+s) for a,b in E)
    with (p/"tests").open("w") as out:
        def send(n,u,v,E,mode):
            adj = [0]*n
            for a,b in E:
                assert a!=b and not (adj[a]>>b)&1
                adj[a] |= 1<<b
                adj[b] |= 1<<a
            print(n,u,v,mode,*adj,file=out)
        for n in range(4,23,2):
            def record(kind,u,v,E,adjacent=False):
                types[n,kind]+=1
                if n<=18:
                    pool[n].append((u,v,E))
                if kind!="bare" and not adjacent:
                    send(n,u,v,E,0)
                if kind=="bare" and n<=14:
                    U = {b if a==u else a for a,b in E if u in (a,b)}
                    V = {b if a==v else a for a,b in E if v in (a,b)}
                    if not U&V:
                        send(n,u,v,E,1)
            for E,tr in roots[n]:
                if not tr:
                    record("bare",0,1,E)
            for i in range(8,n-7,2):
                j=n-i
                for a,b,E in pool[i]:
                    for c,d,F in pool[j]:
                        record("series",a,i+d,E+shifted(F,i)+((b,i+c),))
            # Parallel with a wire has adjacent poles: useful internally,
            # but closing it directly would not give a simple cubic core.
            if n<=18:
                for a,b,E in pool[n-2]:
                    record("parallel-wire",0,1,((0,1),(0,2+a),(1,2+b))+shifted(E,2),True)
            for i in range(8,(n-2)//2+1,2):
                j=n-2-i
                for t,(a,b,E) in enumerate(pool[i]):
                    for c,d,F in (pool[j][t:] if i==j else pool[j]):
                        record("parallel",0,1,((0,2+a),(1,2+b),(0,2+i+c),(1,2+i+d))
                               +shifted(E,2)+shifted(F,2+i))
            for k in range(4,n-7,2):
                for E,tr in roots[k]:
                    for q in (1,2):
                        if k+8*q>n: continue
                        for positions in combinations(range(len(E)),q):
                            replaced = {E[t] for t in positions}
                            if any(t.isdisjoint(replaced) for t in tr): continue
                            base = tuple(e for e in E if e not in replaced)
                            a,b = E[positions[0]]
                            if q==1:
                                for c,d,F in pool[n-k]:
                                    record("poly-1",0,1,base+shifted(F,k)+((a,k+c),(b,k+d)))
                            else:
                                h,l = E[positions[1]]
                                for i in range(8,n-k-7,2):
                                    s=k+i
                                    for c,d,F in pool[i]:
                                        for e,f,H in pool[n-s]:
                                            record("poly-2",0,1,base+shifted(F,k)+shifted(H,s)+
                                                   ((a,k+c),(b,k+d),(h,s+e),(l,s+f)))
            print("Network construction",n,{k:v for (m,k),v in types.items() if m==n},
                  flush=True)
    with (p/"tests").open() as inp:
        subprocess.run(["./solve"],cwd=p,stdin=inp,check=True,timeout=160)
```
