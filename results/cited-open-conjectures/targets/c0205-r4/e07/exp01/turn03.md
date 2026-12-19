```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, groupby, product
from math import comb, factorial, prod
import base64, hashlib, subprocess, tempfile, time, zlib
from pathlib import Path
import networkx as nx

# Self-contained: no files from earlier runs are needed.
start = time.monotonic()
profiles = [(r,p,q,l,h) for r,p,q in [(0,4,9),(0,5,8),(0,6,7),(1,5,7),(1,6,6)]
            for l in range(3-r,13-3*r-q) for h in range(q+4*r+l,13+r)]
assert len(profiles) == 14

# Why a component on m>9 split vertices is impossible:
# At a common head v, the X sides are disjoint. This does not require
# extrapolating the previous order's check: in G=D-v their external
# out-neighborhoods have size <=2. If two X sides overlap, their intersection
# cannot send an arc to v (each sole-crossing tail is outside the other X).
# It therefore has >=3 external out-neighbors in G. Submodularity of external
# out-neighborhood size gives <=1 for the union. At least two in-neighbors
# of v lie outside the union, since d-(v)>=4 and only the two tails inside
# can enter v. Thus deleting v and the union's <=1 neighbors disconnects D.
# Reverse for common tails. At a head of heavy degree d the disjoint X sides
# consequently use <=12-(4-d) vertices: none contains the head itself or a
# nonheavy in-neighbor. The dual bound holds at a tail. A tree component on
# m vertices thus needs 11(m-1) <= 8m+2(m-1), i.e. m<=9.
assert [m for m in range(1,15) if 11*(m-1) <= 8*m+2*(m-1)] == list(range(1,10))

@cache
def labeled(a,b,c,limit):
    if c == 0:
        return int(a == b == 0)
    if not a:
        return int(b == c)
    total = 0
    for i in range(1,a+1):
        for j in range(b+1):
            if i+j > limit or a+b-i-j < c-1:
                continue
            t = i**(j-1)*j**(i-1) if j else int(i == 1)
            total += comb(a-1,i-1)*comb(b,j)*t*labeled(a-i,b-j,c-1,limit)
    return total

trees = []
sizes = {}
def rooted(g,colors,v,parent):
    child = [rooted(g,colors,w,v) for w in g[v] if w != parent]
    codes = sorted(k for k,_ in child)
    return (str(colors[v])+"("+"".join(codes)+")",
            prod(a for _,a in child)*prod(factorial(n) for n in Counter(codes).values()))
@cache
def treecode(i,t=-1,j=-1,rev=0):
    g,s,cen = trees[i]
    colors = [2*(v in (t,j))+(b^rev) for v,b in enumerate(s)]
    if len(cen)==1:
        return rooted(g,colors,cen[0],-1)
    a,b=cen
    k,x=rooted(g,colors,a,b)
    m,y=rooted(g,colors,b,a)
    return "["+"".join(sorted((k,m)))+"]", x*y*(1+(k==m))

seen_component=set()
for n in range(1,10):
    for G in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        g=tuple(tuple(G[v]) for v in range(n))
        ds=nx.single_source_shortest_path_length(G,0)
        cen=tuple(nx.center(G))
        for flip in (0,1):
            s=tuple((ds[v]&1)^flip for v in range(n))
            i=len(trees)
            trees.append((g,s,cen))
            k,_=treecode(i)
            if k not in seen_component:
                seen_component.add(k)
                sizes.setdefault((s.count(0),s.count(1)),[]).append(i)

def enumerate_reps(r,p,q,h):
    a,b=p+r,q+r
    c=a+b-h
    reps={}
    for ss in combinations_with_replacement(sorted(sizes),c):
        if tuple(map(sum,zip(*ss)))!=(a,b):
            continue
        pools=[combinations_with_replacement(sizes[k],len(list(gr))) for k,gr in groupby(ss)]
        for groups in product(*pools):
            F=tuple(i for group in groups for i in group)
            H=[(k,v) for k,i in enumerate(F) for v,s in enumerate(trees[i][1]) if not s]
            T=[(k,v) for k,i in enumerate(F) for v,s in enumerate(trees[i][1]) if s]
            pos={x:j for j,x in enumerate(H)}
            rows=[sum(1<<pos[k,w] for w in trees[F[k]][0][v]) for k,v in T]
            for u,j in (product(range(b),range(a)) if r else [(-1,-1)]):
                if r and rows[u]>>j&1:
                    continue
                tk,tv=T[u] if r else (-1,-1)
                hk,hv=H[j] if r else (-1,-1)
                def code(rev):
                    parts=[treecode(i,tv if k==tk else -1,hv if k==hk else -1,rev)
                           for k,i in enumerate(F)]
                    keys=tuple(sorted(key for key,_ in parts))
                    aut=prod(x for _,x in parts)*prod(factorial(x) for x in Counter(keys).values())
                    return keys,aut
                key,aut=code(0)
                rev=code(1)[0] if p==q else key
                canon=min(key,rev)
                if canon in reps:
                    continue
                assert factorial(p)*factorial(q)%aut==0
                weight=factorial(p)*factorial(q)//aut*(1+(rev!=key))
                A=rows.copy()
                if r:
                    A=[x^((1<<j)^(1<<p)) if ((x>>j)^(x>>p))&1 else x for x in A]
                    A[u],A[q]=A[q],A[u]
                reps[canon]=(tuple(A),weight)
    expected=labeled(a,b,c,9)
    if r:
        assert expected*(a*b-h)%(a*b)==0
        expected=expected*(a*b-h)//(a*b)
    assert sum(w for A,w in reps.values())==expected
    return [v for k,v in sorted(reps.items())]

# Exact tree DP: a child sends all cuts compatible with its entire subtree.
# At a split vertex, child-side masks must be disjoint; their union must
# leave enough P tails (head case) or Q heads (tail case) for degree >=4.
# Inclusion-dominated partial unions are unnecessary for this monotone test.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
constexpr int N=13,F=8191;
int pc[F+1],P,Q,T,C,r,p,q,l,h,heavy[N],backh[N],mx[N],mi[N],oh[F+1],du[F+1],
    mo[F+1],im[F+1],eid[N][N],hd[N],td[N],loH[N],loT[N],upH[N],upT[N],Vseen[26];
int one(int i){return 1<<i;}
int idx(int x){return __builtin_ctz(x);}
struct Cut {unsigned short x,y;};
struct Edge {int u,v;vector<Cut> d;};
vector<Edge> E;
vector<int> inc[26];
vector<int> minimal(vector<int> a){
    sort(a.begin(),a.end(),[](int x,int y){return pc[x]!=pc[y]?pc[x]<pc[y]:x<y;});
    a.erase(unique(a.begin(),a.end()),a.end());
    vector<int>b;
    for(int x:a){bool ok=true;for(int y:b)if(!(y&~x)){ok=false;break;}if(ok)b.push_back(x);}
    return b;
}
bool tree(int w,int parent){
    Vseen[w]=1;
    bool head=w>=N;
    int v=w%N,g=head?P:Q;
    int cap=pc[g]-int(bool(g&one(v)))-(head?loH[v]:loT[v]);
    vector<vector<int>> choices;
    for(int k:inc[w])if(k!=parent){
        Edge &e=E[k];
        if(!tree(head?e.u:N+e.v,k))return false;
        vector<int> ms;
        for(Cut c:e.d)ms.push_back(head?c.x:c.y);
        choices.push_back(minimal(ms));
    }
    sort(choices.begin(),choices.end(),[](auto &a,auto &b){return a.size()<b.size();});
    vector<int> unions={0};
    for(auto &ms:choices){
        vector<int> next;
        bool seen[F+1]={};
        for(int x:unions)for(int y:ms)if(!(x&y)){
            int z=x|y;
            if(!seen[z] && pc[z&g]<=cap){seen[z]=true;next.push_back(z);}
        }
        unions=minimal(next);if(unions.empty())return false;
    }
    if(parent<0)return !unions.empty();
    auto &d=E[parent].d;
    d.erase(remove_if(d.begin(),d.end(),[&](Cut c){
        int x=head?c.x:c.y;
        for(int y:unions)if(!(x&y) && pc[(x|y)&g]<=cap)return false;
        return true;
    }),d.end());
    return !d.empty();
}
int test(){
    int sh=3*p-l,st=3*q-l;
    for(int i=0;i<N;i++){
        hd[i]=pc[backh[i]];td[i]=pc[heavy[i]];
        loH[i]=(C&one(i))?max(0,4-hd[i]):0;
        loT[i]=(T&one(i))?max(0,4-td[i]):0;
        sh-=loH[i];st-=loT[i];
        mx[i]=((P&one(i))?F:(Q|heavy[i]))&~one(i);
        mi[i]=((Q&one(i))?F:(P|backh[i]))&~one(i);
    }
    if(min(sh,st)<0)return 1;
    for(int i=0;i<N;i++){
        upH[i]=min(p-int(bool(P&one(i))),loH[i]+sh);
        upT[i]=min(q-int(bool(Q&one(i))),loT[i]+st);
        if(loH[i]>upH[i]||loT[i]>upT[i])return 1;
    }
    for(int x=1;x<=F;x++){
        int z=x&(x-1),i=idx(x);
        oh[x]=oh[z]|heavy[i];du[x]=du[z]|(oh[z]&heavy[i]);
        mo[x]=mo[z]|mx[i];im[x]=im[z]|mi[i];
    }
    for(int a=0;a<N;a++)for(int b=0;b<a;b++){
        int S=one(a)|one(b),V=F^S;
        for(int X=(V-1)&V;X;X=(X-1)&V){
            int Y=V^X,J=Y&oh[X];
            if(pc[X]<2||pc[Y]<2||pc[J]!=1||(du[X]&J))continue;
            int v=idx(J),B=backh[v]&X,u=idx(B);
            assert(pc[B]==1);
            if(((S|B)&~mo[X^B])||((S|J)&~im[Y^J]))continue;
            int px=pc[P&X],qy=pc[Q&Y],ca=pc[C&~Y],ta=pc[T&~X];
            int da=max(0,4-ca),db=max(0,4-ta),ml=l-2+r;
            if((px && da>min(ml,q-qy))||(qy && db>min(ml,p-px)))continue;
            int al=px*da,bl=qy*db;
            if(al+bl>l)continue;
            int ax=0,by=0,cy=0,tx=0,sumH=0,sumT=0;
            bool ok=true;
            for(int i=0;i<N && ok;i++){
                int k=one(i);
                if(C&k){
                    int avail=p-int(bool(P&k))-((Y&k)?px:0);
                    if(avail<loH[i])ok=false;
                    sumH+=min(upH[i],avail);
                    if(Y&k)cy+=loH[i];
                    else ax+=min(upH[i],px-int(bool(P&X&k)));
                }
                if(T&k){
                    int avail=q-int(bool(Q&k))-((X&k)?qy:0);
                    if(avail<loT[i])ok=false;
                    sumT+=min(upT[i],avail);
                    if(X&k)tx+=loT[i];
                    else by+=min(upT[i],qy-int(bool(Q&Y&k)));
                }
            }
            if(!ok||sumH<3*p-l||sumT<3*q-l)continue;
            al=max(al,3*px-ax);bl=max(bl,3*qy-by);
            if(al+bl>l||al+tx>3*(q-qy)||bl+cy>3*(p-px))continue;
            E[eid[u][v]].d.push_back({(unsigned short)X,(unsigned short)Y});
        }
    }
    for(auto &e:E)if(e.d.empty())return 2;
    memset(Vseen,0,sizeof Vseen);
    for(int i=0;i<26;i++)if(!inc[i].empty()&&!Vseen[i]&&!tree(i,-1))return 3;
    return 4;
}
int main(){
    for(int i=0;i<=F;i++)pc[i]=__builtin_popcount(i);
    while(scanf("%d%d%d%d%d",&r,&p,&q,&l,&h)==5){
        P=one(p)-1;Q=(one(q)-1)<<p;C=F^Q;T=F^P;
        memset(heavy,0,sizeof heavy);memset(backh,0,sizeof backh);
        E.clear();for(auto &a:inc)a.clear();
        for(int t=0;t<q+r;t++){
            int row;assert(scanf("%d",&row)==1);
            for(int j=0;j<p+r;j++)if(row&one(j)){
                int u=p+t,v=j<p?j:N-1,k=E.size();assert(u!=v);
                inc[u].push_back(k);inc[N+v].push_back(k);eid[u][v]=k;
                E.push_back({u,v,{}});heavy[u]|=one(v);backh[v]|=one(u);
            }
        }
        assert((int)E.size()==h);printf("%d\n",test());
    }
}
'''
allreps={}
jobs=[]
for z in profiles:
    r,p,q,l,h=z
    key=r,p,q,h
    if key not in allreps:
        allreps[key]=enumerate_reps(*key)
    jobs.extend((z,A,w) for A,w in allreps[key])
print("component bound passed, profile-weighted representatives:",len(jobs),flush=True)
with tempfile.TemporaryDirectory() as d:
    exe=str(Path(d)/"pack")
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",exe,"-"],input=src,text=True,check=True)
    data="".join(" ".join(map(str,(*z,*A)))+"\n" for z,A,w in jobs)
    ans=list(map(int,subprocess.run([exe],input=data,text=True,capture_output=True,check=True,
                                     timeout=245).stdout.split()))
assert len(ans)==len(jobs)
survivors=bytearray()
total=[0]*5
for iz,z in enumerate(profiles):
    r,p,q,l,h=z
    a,b=p+r,q+r
    c=a+b-h
    full=labeled(a,b,c,14)
    if r:
        assert full*(a*b-h)%(a*b)==0
        full=full*(a*b-h)//(a*b)
    count=Counter();weight=Counter()
    for (zz,A,w),s in zip(jobs,ans):
        if zz!=z:continue
        count[s]+=1;weight[s]+=w
        if s==4:survivors.extend(bytes([iz,*A]))
    weight[0]=full-sum(weight.values())
    for s in range(5):total[s]+=weight[s]
    print(z,"component-bound fail (labeled)",weight[0],
          "| degree-fail, empty-domain, joint-tree-fail, unresolved (orbits)",
          [count[s] for s in range(1,5)],flush=True)
assert sum(total)==46232031785
print("labeled profile/forest totals by stage",total)
print("remaining-orbit bytes",len(survivors),"sha256",hashlib.sha256(survivors).hexdigest())
blob=base64.b85encode(zlib.compress(survivors,9)).decode()
if len(blob)<=18000:
    print("remaining records zlib+b85: [zero-based profile index, q+r head-bitmask rows]",blob)
print("seconds",round(time.monotonic()-start,2))
```
