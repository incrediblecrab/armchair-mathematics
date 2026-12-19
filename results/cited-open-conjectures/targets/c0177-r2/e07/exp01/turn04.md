```python
from itertools import combinations, permutations, chain
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess

# Independently computed Burnside orbit counts from turn 2.
specs = """
000230212320000 1404
000230221311000 5256
000230230302000 352
000231112310100 5440
000231121301100 20736
000231130301010 1888
000231202220100 7952
000231211211100 31296
000231211220010 31104
001130131311000 1296
001130221221000 4120
001131031301100 1296
001131031310010 3680
001131121211100 31680
001131121220010 62208
001131121310001 20880
001132021201200 8240
001132111111200 15840
001132111120110 62592
001132120210011 15904
001133110110111 5528
001220212221000 4100
001221112211100 93744
001221112220010 46872
001221202220001 11916
001221211211001 23610
001222102111200 46872
001222102120110 9664
001222111111110 93600
001222111201101 93528
011121121111110 94416
011121121201101 62664
"""
E = list(combinations(range(6), 2))
orders = [(0,) + p for p in permutations(range(1,5)) if p[0] < p[-1]]
perms = [(p, tuple(E.index(tuple(sorted((p[u],p[v])))) for u,v in E))
         for p in permutations(range(6))]

def normalize(q):
    i = q.index(0)
    q = q[i:] + q[:i]
    return min(q, q[:1] + q[:0:-1])

def generators(key):
    m = list(map(int,key))
    ends = [[(i,k) for i,e in enumerate(E) if v in e for k in range(m[i])]
            for v in range(6)]
    ident = tuple(range(6))
    aut = {p:q for p,q in perms if all(m[i] == m[j] for i,j in enumerate(q))}
    def action(p, si=-1, swap=()):
        g = []
        for v in range(6):
            t = [ends[p[v]].index((aut[p][i], swap[k] if i == si else k))
                 for i,k in ends[v]]
            g.extend([p[v]] + [orders.index(normalize(tuple(t[i] for i in o))) for o in orders])
        return g
    subgroup, gs = {ident}, []
    for p in aut:
        if p not in subgroup:
            gs.append(p)
            todo = list(subgroup)
            while todo:
                a = todo.pop()
                for b in gs:
                    c = tuple(b[j] for j in a)
                    if c not in subgroup:
                        subgroup.add(c)
                        todo.append(c)
    assert len(subgroup) == len(aut)
    moves = [action(p) for p in gs]
    for i,n in enumerate(m):
        if i == min(q[i] for q in aut.values()):
            for j in range(1,n):
                s = list(range(n))
                s[j-1],s[j] = s[j],s[j-1]
                moves.append(action(ident,i,s))
    return moves

src = r'''
#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
using M=uint32_t;
U bit(int i){return U(1)<<i;}
const U ALL=(U(1)<<80)-1, AA=(U(1)<<10)-1, SINGLE=(U(1)<<20)-1;
const int rad[]={1,1,2,3}, pw[]={1,12,144,1728,20736,248832}, N=2985984;
int ringord[12][5], d5[12][5][5], colorof[12][80][5], bp[12][80];
U bad[12][5][4][3], anchor;
int matev[30], mult[6][6], seqv[6], X[6], chosen[6], adj[30][3];
M across[30][12];
U tab[6][6][12][12][80];
const U *linktab[6][6];
string key;

void init(){
    array<int,5> q={0,1,2,3,4};
    int o=0;
    do{
        if(q[1]>q[4])continue;
        for(int i=0;i<5;i++){
            ringord[o][i]=q[i];
            for(int j=0;j<5;j++)d5[o][q[i]][q[j]]=min(abs(i-j),5-abs(i-j));
        }
        int count[3]={0,10,20};
        for(int z=0;z<1024;z++){
            int c[5],a=0,b=0;
            for(int j=0;j<5;j++){c[j]=(z>>(2*j))&3;a+=c[j]==2;b+=c[j]==3;}
            bool ok=true;
            for(int j=0;j<5;j++)if(c[j]==c[(j+1)%5])ok=false;
            if(!ok||a>1||b>1||a+b==0)continue;
            int s=count[a+b==2?2:b]++;
            bp[o][s]=-1;
            for(int j=0;j<5;j++){
                colorof[o][s][q[j]]=c[j];
                if(c[j]==3)bp[o][s]=q[j];
                for(int i=0;i<5;i++)for(int r=d5[o][i][q[j]];r<=2;r++)
                    bad[o][i][c[j]][r]|=bit(s);
            }
            if(o==0){
                int j=0;while(c[j]>=2)j++;
                if(c[j]==0)anchor|=bit(s);
            }
        }
        assert(count[0]==10&&count[1]==20&&count[2]==80);
        o++;
    }while(next_permutation(q.begin()+1,q.end()));
    assert(o==12);
}

void setup(){
    memset(mult,0,sizeof mult);
    int deg[6]={},i=0;
    for(int u=0;u<6;u++)for(int v=u+1;v<6;v++){
        int n=key[i++]-'0';
        mult[u][v]=mult[v][u]=n;
        for(int j=0;j<n;j++){
            int a=5*u+deg[u]++,b=5*v+deg[v]++;
            matev[a]=b;matev[b]=a;
        }
    }
    for(int v=0;v<6;v++)assert(deg[v]==5);
    int used=0;
    for(int d=0;d<6;d++){
        int best=-1,score=-1;
        for(int v=0;v<6;v++)if(!(used>>v&1)){
            int s=0;for(int u=0;u<6;u++)if(used>>u&1)s+=mult[v][u];
            if(s>score){best=v;score=s;}
        }
        seqv[d]=best;used|=1<<best;
    }
    // A length-at-most-three conflict using two links can only be B-link-ring-link-B.
    for(int i=0;i<30;i++)for(int o=0;o<12;o++){
        int j=matev[i];M mask=0;
        for(int t=0;t<5;t++)if(d5[o][j%5][t]==1)mask|=M(1)<<matev[5*(j/5)+t];
        across[i][o]=mask;
    }
    for(int d=0;d<6;d++)for(int e=d+1;e<6;e++){
        int u=seqv[d],v=seqv[e];
        if(!mult[u][v])continue;
        for(int o=0;o<12;o++)for(int t=0;t<12;t++)for(int s=0;s<80;s++){
            U m=ALL;
            for(int j=0;j<5;j++){
                int k=matev[5*u+j];if(k/5!=v)continue;
                for(int p=0;p<5;p++){
                    int c=colorof[o][s][p],r=rad[c]-1-d5[o][p][j];
                    if(r>=0)m&=~bad[t][k%5][c][r];
                }
            }
            tab[d][e][o][t][s]=m;
        }
    }
}

U allowed(int b,int ex){return b?(ex?ALL:SINGLE):AA;}
bool pack_dfs(int d,int b,int ex,M usedB,const U *dom){
    int v=seqv[d],o=X[v];
    U opts=dom[d]&allowed(b,ex);
    while(opts){
        uint64_t lo=uint64_t(opts);
        int s=lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(opts>>64));
        opts&=opts-1;
        M nextB=usedB;
        if(s>=10){
            int p=5*v+bp[o][s];
            if(usedB&across[p][X[matev[p]/5]])continue;
            nextB|=M(1)<<p;
        }
        int nb=b-(s>=10),ne=ex-(s>=20);
        U permit=allowed(nb,ne),next[6];
        bool ok=true;
        for(int j=d+1;j<6;j++){
            U m=dom[j]&permit;
            if(linktab[d][j])m&=linktab[d][j][s];
            if(!m){ok=false;break;}
            next[j]=m;
        }
        if(ok&&(d==5||pack_dfs(d+1,nb,ne,nextB,next))){
            chosen[v]=s;return true;
        }
    }
    return false;
}
bool solve(int b,int ex){
    U dom[6];fill(dom,dom+6,allowed(b,ex));dom[0]&=anchor;
    return pack_dfs(0,b,ex,M(0),dom);
}

string verify(int &b,int &ex){
    string out(30,'?');
    for(int v=0;v<6;v++)for(int j=0;j<5;j++){
        int o=X[v],p=ringord[o][j],i=5*v+p;
        out[i]='0'+colorof[o][chosen[v]][p];
        adj[i][0]=5*v+ringord[o][(j+4)%5];
        adj[i][1]=5*v+ringord[o][(j+1)%5];adj[i][2]=matev[i];
    }
    b=count(out.begin(),out.end(),'3');
    ex=b+count(out.begin(),out.end(),'2')-6;
    for(int i=0;i<30;i++)for(int j:adj[i]){
        assert(out[i]!=out[j]);
        if(out[i]<'2')continue;
        for(int k:adj[j])if(k!=i){
            assert(out[i]!=out[k]);
            if(out[i]=='3')for(int l:adj[k])if(l!=i)assert(out[l]!=out[i]);
        }
    }
    return out;
}

long long hist[7][7],weighted[7][7];
bool emitted[7][7];
void test_assignment(int id,int orbit){
    for(int i=0;i<6;i++){X[i]=id%12;id/=12;}
    for(int d=0;d<6;d++)for(int e=d+1;e<6;e++){
        int u=seqv[d],v=seqv[e];
        linktab[d][e]=mult[u][v]?tab[d][e][X[u]][X[v]]:nullptr;
    }
    int b=0;
    while(b<=6&&!solve(b,b))b++;
    if(b==7){
        cout<<"NEGATIVE "<<key;for(int x:X)cout<<" "<<x;
        cout<<endl;exit(42);
    }
    int used,ex;
    string cb=verify(used,ex);assert(used==b);
    int best=ex;string ch=cb;
    for(int i=0;i<ex;i++)if(solve(6,i)){
        ch=verify(used,best);assert(best==i);break;
    }
    hist[b][best]++;weighted[b][best]+=orbit;
    if(!emitted[b][best]){
        emitted[b][best]=true;
        cout<<"EX "<<b<<" "<<best+6<<" "<<key;
        for(int x:X)cout<<" "<<x;
        cout<<" "<<cb<<" "<<ch<<endl;
    }
}

int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    int expected,ng;
    while(cin>>key>>expected>>ng){
        setup();memset(hist,0,sizeof hist);memset(weighted,0,sizeof weighted);
        vector<int>L(1728*ng),H(1728*ng);
        for(int g=0;g<ng;g++){
            int shift[6][12];
            for(int v=0;v<6;v++){
                int w;cin>>w;
                for(int j=0;j<12;j++){int t;cin>>t;shift[v][j]=pw[w]*t;}
            }
            for(int i=0;i<1728;i++){
                int a=i%12,b=(i/12)%12,c=i/144;
                L[i*ng+g]=shift[0][a]+shift[1][b]+shift[2][c];
                H[i*ng+g]=shift[3][a]+shift[4][b]+shift[5][c];
            }
        }
        vector<unsigned char> seen(N,0);vector<int> queue;
        int norb=0,total=0;
        for(int x=0;x<N;x++)if(!seen[x]){
            seen[x]=1;queue.clear();queue.push_back(x);
            for(size_t j=0;j<queue.size();j++){
                int y=queue[j];
                const int *l=&L[(y%1728)*ng],*h=&H[(y/1728)*ng];
                for(int g=0;g<ng;g++){
                    int z=l[g]+h[g];
                    if(!seen[z]){seen[z]=1;queue.push_back(z);}
                }
            }
            test_assignment(x,queue.size());norb++;total+=queue.size();
        }
        assert(total==N&&norb==expected);
        cout<<"DONE "<<key<<" "<<norb;
        for(int b=0;b<=6;b++)for(int e=0;e<=6;e++)if(hist[b][e])
            cout<<" "<<b<<":"<<e+6<<":"<<hist[b][e]<<":"<<weighted[b][e];
        cout<<endl;
    }
}
'''

def certificate(key,X):
    import networkx as nx
    G=nx.Graph()
    G.add_nodes_from(range(30))
    deg=[0]*6
    for v,o in enumerate(X):
        q=orders[o]
        G.add_edges_from((5*v+q[j-1],5*v+q[j]) for j in range(5))
    for (u,v),m in zip(E,map(int,key)):
        for _ in range(m):
            G.add_edge(5*u+deg[u],5*v+deg[v])
            deg[u]+=1;deg[v]+=1
    assert deg==[5]*6 and nx.is_connected(G)
    print("NEGATIVE edges",sorted(tuple(sorted(e)) for e in G.edges()),flush=True)
    D=dict(nx.all_pairs_shortest_path_length(G))
    def pack(r):
        H=nx.Graph()
        H.add_nodes_from(G)
        H.add_edges_from((u,v) for u,v in combinations(G,2) if D[u][v]>r)
        return H
    HA,HB=pack(2),pack(3)
    nb=np=0
    for B in chain([()],nx.enumerate_all_cliques(HB)):
        nb+=1
        H=HA.subgraph(set(G)-set(B))
        for A in nx.find_cliques(H) if len(H) else [()]:
            R=G.subgraph(set(H)-set(A))
            C=next(c for c in nx.cycle_basis(R) if len(c)%2)
            assert all(G.has_edge(C[i-1],C[i]) for i in range(len(C)))
            print("B,A,odd_cycle",sorted(B),sorted(A),C)
            np+=1
    print("certificate_counts",nb,np)

rows=[]
for line in specs.strip().splitlines():
    key,n=line.split()
    gs=generators(key)
    rows.append(f"{key} {n} {len(gs)}")
    rows.extend(" ".join(map(str,g)) for g in gs)

counts,weights=Counter(),Counter()
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp"
    path.write_text(src)
    exe=Path(td)/"test"
    subprocess.run(["g++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    inp=Path(td)/"cases"
    inp.write_text("\n".join(rows)+"\n")
    with inp.open() as f, subprocess.Popen([str(exe)],stdin=f,stdout=subprocess.PIPE,text=True) as p:
        for line in p.stdout:
            print(line,end="",flush=True)
            a=line.split()
            if a[0]=="NEGATIVE":
                certificate(a[1],list(map(int,a[2:])))
            if a[0]=="DONE":
                nr=nw=0
                for item in a[3:]:
                    b,h,r,w=map(int,item.split(":"))
                    ix=int(max(a[1])),b,h
                    counts[ix]+=r; weights[ix]+=w
                    nr+=r; nw+=w
                assert nr==int(a[2]) and nw==12**6
        rc=p.wait()
        if rc==42:
            raise SystemExit
        assert rc==0
assert sum(counts.values())==919678 and sum(weights.values())==32*12**6
print("TOTAL (max_multiplicity,min_B,independently_min_hits): (orbits,assignments)",
      {k:(counts[k],weights[k]) for k in sorted(counts)})
```
