```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

# Resolve actual orderability, rather than just rectangle feasibility, for
# the surviving 37+37 two-block case with five neighbours of c on each
# side. This contains the entire unresolved two-block case at budget 88.
# The unique 37-edge type from turn 12 is the complement of the C5 blow-up
# below: we verify its size, triangle-freeness and its 30 admissible masks.
# Any completion contains a minimal set of crossing blue edges hitting
# all red K5 rectangles. Deleting other crossing edges preserves BOTH
# avoidance properties, so it suffices to order these minimal graphs.

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
int ord[25],deficit; U N[25];
unsigned long long nodes,limit;
bool stopped,found;
struct Trie {
    vector<array<int,25>> t{1};
    void read(){
        int k;scanf("%d",&k);
        while(k--){
            int z=0;
            for(int i=0;i<13;i++){
                int v;scanf("%d",&v);
                int y=t[z][v];
                if(!y){y=t.size();t[z][v]=y;t.emplace_back();}
                z=y;
            }
        }
    }
} L,R;
void dfs(int j,int l,int r,U used,U one,U three,U earned,int loss){
    if(found||stopped)return;
    if(++nodes>limit){stopped=true;return;}
    if(j==25){found=true;return;}
    for(int v=0;v<25;v++){
        int a=l,b=r;
        if(v<12||v==24){a=L.t[l][v];if(!a)continue;}
        if(v>=12){b=R.t[r][v];if(!b)continue;}
        U bit=1u<<v,s=N[v]&used,newthree=three,newearned=earned;
        bool t2=false,t4=false,c2=false,c4=false,hit=false;
        for(int k=j-1;k>=0;k--){
            U i=1u<<ord[k];if(!(s&i))continue;
            if(t4){hit=true;break;}
            bool t1=one&i,t3=three&i;
            if(t1&&!t2)c2=true;
            if(t1&&t2&&!t3)newearned|=i;
            if(t1&&t2&&t3)c4=true;
            if(t2)newthree|=i;
            t2|=t1;t4|=t3;
        }
        if(hit)continue;
        int x=loss+(j>=2&&!c2)+(j>=4&&!c4);
        if(x>deficit)continue;
        ord[j]=v;
        U rem=((1u<<25)-1) & ~(used|bit),newone=one|s;
        int miss=x;
        for(int k=0;k<=j;k++){
            U z=1u<<ord[k];
            if(!(rem&N[ord[k]])){
                miss+=(k<24&&!(newone&z));
                miss+=(k<22&&!(newearned&z));
            }
        }
        if(miss<=deficit)dfs(j+1,a,b,used|bit,newone,newthree,newearned,x);
        if(found||stopped)return;
    }
}
int main(int argc,char**argv){
    if(argv[1][0]=='w'){
        int w[]={0,0,0,1,1,1,2,2,3,3,4,4};
        do{
            U m=0,z=0;bool ok=true;
            for(int j=11;j>0&&ok;j--){
                U s=0;for(int i=0;i<j;i++){
                    int d=abs(w[i]-w[j]);if(d!=1&&d!=4)s|=1u<<i;
                }
                if(s&z){ok=false;break;}
                U o=s&m;if(o)z|=s&~((2u*(o&-o))-1);
                m|=s&(s-1);
            }
            if(ok){for(int i:w)printf("%d",i);puts("");}
        }while(next_permutation(w,w+12));
        return 0;
    }
    scanf("%d%llu",&deficit,&limit);
    for(U &v:N)scanf("%x",&v);
    L.read();R.read();dfs(0,0,0,0,0,0,0,0);
    printf("%s %llu",found?"ORDER":stopped?"UNKNOWN":"EXHAUSTED",nodes);
    if(found)for(int v:ord)printf(" %d",v);
    puts("");
}
'''
V=range(12)
pairs=list(combinations(V,2))
groups=((0,1,2),(3,4,5),(6,7),(8,9),(10,11))
colour=[k for k,g in enumerate(groups) for _ in g]
def blue(i,j):
    return (colour[i]-colour[j])%5 not in (1,4)
internal={(i,j) for i,j in pairs if blue(i,j)}
red=set(pairs)-internal
assert len(internal)==37 and not any(set(combinations(q,2))<=red for q in combinations(V,3))
def bits(x):
    while x:
        a=x&-x;x-=a;yield a.bit_length()-1
def path(q):
    a,b,c,d,e,f=q
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
def verifier(N,order):
    E=list(combinations(range(25),2))
    B={(i,j) for i,j in E if N[order[i]]>>order[j]&1}
    r=sum(all(p not in B for p in combinations(q,2)) for q in combinations(range(25),5))
    a=sum(all(p in B for p in path(q)) for q in combinations(range(25),6))
    assert (r,a)==(0,0)
    print("verified red mask",hex(sum(1<<j for j,p in enumerate(E) if p not in B)),
          "blue budget",len(B),"red K5 / 53130",r,"blue AP6 / 177100",a,flush=True)

with TemporaryDirectory() as d:
    p=Path(d)/'merge.cpp';exe=Path(d)/'merge'
    p.write_text(src)
    subprocess.run(['c++','-O3','-std=c++17',str(p),'-o',str(exe)],check=True)
    words=[tuple(map(int,w)) for w in subprocess.check_output([str(exe),'words'],text=True).split()]
    def bluew(w,i,j):return (w[i]-w[j])%5 not in (1,4)
    masks={sum(1<<k for k,(i,j) in enumerate(pairs) if bluew(w,i,j)) for w in words}
    assert len(masks)==30
    for w in words:
        assert all(not all(bluew(w,i,j) for i,j in path(q)) for q in combinations(V,6))

    # Enumerate ordered 13-sets up to permuting equal-colour vertices.
    # Normalize c's five neighbours to the first b_i vertices of each part.
    # Store every admissible order of these now-labelled rooted blocks.
    orders=defaultdict(set)
    five=[sum(1<<i for i in q) for q in combinations(V,5)]
    for w in words:
        for gap in range(13):
            seq=list(V);seq.insert(gap,12)
            forbidden=set()
            for q in combinations(seq,6):
                if 12 not in q:continue
                P=path(q)
                if all(bluew(w,i,j) for i,j in P if 12 not in (i,j)):
                    forbidden.add(sum(1<<min(i,j) for i,j in P if 12 in (i,j)))
            for b in five:
                if any(b&u==u for u in forbidden):continue
                slots=[];choices=[];root=0
                for h,G in enumerate(groups):
                    yes=tuple(i for i in V if w[i]==h and b>>i&1)
                    no=tuple(i for i in V if w[i]==h and not b>>i&1)
                    k=len(yes)
                    slots.extend((yes,no))
                    choices.extend((tuple(permutations(G[:k])),tuple(permutations(G[k:]))))
                    root |= sum(1<<i for i in G[:k])
                for pp in product(*choices):
                    q=[None]*12
                    for places,labels in zip(slots,pp):
                        for i,j in zip(places,labels):q[i]=j
                    q.insert(gap,24)
                    orders[root].add(tuple(q))
    roots=sorted(orders)
    print("ordered 12-block masks",len(masks),"colour words",len(words),
          "root types before reflection",len(roots),"rooted orders",sum(map(len,orders.values())),flush=True)

    def partition(root):
        return [tuple(i for i in g if ((root>>i)&1)==b)
                for g in groups for b in (0,1) if any(((root>>i)&1)==b for i in g)]
    @lru_cache(None)
    def stabilizer(root):
        parts=partition(root);out=[]
        for choices in product(*(permutations(g) for g in parts)):
            pi=list(V)
            for g,im in zip(parts,choices):
                for i,j in zip(g,im):pi[i]=j
            out.append(pi)
        return out
    def canon(cross,L,R):
        rows=[0]*12
        for v in bits(cross):
            i,j=divmod(v,12);rows[i]|=1<<j
        cols=sorted(set(rows)-{0})
        lookup={u:[sum(1<<pi[j] for j in bits(u)) for pi in stabilizer(R)] for u in cols}
        parts=partition(L)
        best=None
        for k in range(len(stabilizer(R))):
            a=tuple(y for G in parts for y in sorted(lookup[rows[i]][k] if rows[i] else 0 for i in G))
            if best is None or a<best:best=a
        return best

    candidates={};raw=Counter()
    for a,L in enumerate(roots):
        for R in roots[a:]:
            left=[p for p in red if all(not(L>>i&1) for i in p)]
            right=[p for p in red if all(not(R>>i&1) for i in p)]
            rect=[tuple(12*i+j for i in P for j in Q) for P in left for Q in right]
            cover=defaultdict(int)
            for k,rr in enumerate(rect):
                for v in rr:cover[v]|=1<<k
            seen=set()
            def visit(h,rem):
                if h in seen:return
                seen.add(h)
                if not rem:
                    # An inclusion-minimal hitting set meets some rectangle
                    # in each one of its individual crossing edges alone.
                    private=0
                    for rr in rect:
                        s=h&sum(1<<v for v in rr)
                        if not(s&(s-1)):private|=s
                    if private!=h:return
                    raw[h.bit_count()]+=1
                    key=(L,R,canon(h,L,R))
                    if key not in candidates:candidates[key]=h
                    return
                if h.bit_count()>=6:return
                # A disjoint family of uncovered rectangles is a lower bound.
                dis=0;lb=0
                for k in bits(rem):
                    rr=sum(1<<v for v in rect[k])
                    if not(dis&rr):dis|=rr;lb+=1
                if h.bit_count()+lb>6:return
                k=(rem&-rem).bit_length()-1
                for v in rect[k]:visit(h|(1<<v),rem&~cover[v])
            visit(0,(1<<len(rect))-1)
    print("minimal cross sets by size, raw",dict(raw),"after twin symmetries",
          dict(Counter(h.bit_count() for h in candidates.values())),flush=True)

    @lru_cache(None)
    def filt(root,twins,offset):
        out=[]
        for q in orders[root]:
            if any(q.index(i)>q.index(j) for i,j in twins):continue
            out.append(" ".join(str(i+offset if i!=24 else i) for i in q))
        return str(len(out))+"\n"+"\n".join(out)+"\n"

    def graph(L,R,h):
        B=set(internal)|{(i+12,j+12) for i,j in internal}
        B.update((i,24) for i in bits(L));B.update((i+12,24) for i in bits(R))
        B.update((v//12,12+v%12) for v in bits(h))
        N=[0]*25
        for i,j in B:N[i]|=1<<j;N[j]|=1<<i
        return N
    def simple(N):
        # Every red pair has a triangle-free common red set; every red
        # triple has a blue clique as its common red set. Check both the
        # degree-five bound and the exact edge bounds on such a 12-set.
        for i,j in combinations(range(25),2):
            if N[i]>>j&1:continue
            s=((1<<25)-1)&~(N[i]|N[j]|(1<<i)|(1<<j))
            t=s.bit_count()
            if t>12:return 'red pair'
            if any((s&~(N[k]|1<<k)).bit_count()>5 for k in bits(s)):return 'red triple'
            if t>=6:
                e=sum((s&N[k]).bit_count() for k in bits(s))//2
                if e>4*t-10 or (t==12 and e<37):return 'pair edge bound'
        return None

    for size in (6,5,4,3,2,1,0):
        batch=[(L,R,h) for (L,R,key),h in candidates.items() if h.bit_count()==size]
        if not batch:continue
        start=monotonic();stats=Counter();nodes=0
        for idx,(L,R,h) in enumerate(batch):
            N=graph(L,R,h)
            why=simple(N)
            if why:stats[why]+=1;continue
            if monotonic()-start>72:
                stats['not run']+=1;continue
            data=[]
            for off,root in ((0,L),(12,R)):
                twins=tuple((i,j) for i,j in pairs if colour[i]==colour[j] and
                    (N[off+i]|1<<(off+i))==(N[off+j]|1<<(off+j)))
                data.append(filt(root,twins,off))
            inp=f"{6-size} 6000000\n"+" ".join(format(a,"x") for a in N)+"\n"+"".join(data)
            ans=subprocess.check_output([str(exe),'merge'],input=inp,text=True).split()
            stats[ans[0]]+=1;nodes+=int(ans[1])
            if ans[0]=='ORDER':
                verifier(N,list(map(int,ans[2:])));raise SystemExit
        print("minimal graph budget",84+size,"classes",len(batch),
              dict(stats),"merge nodes",nodes,"seconds",round(monotonic()-start,2),flush=True)
```
