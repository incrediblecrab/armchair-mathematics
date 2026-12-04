```python
from itertools import combinations
from collections import Counter
import json, shutil, subprocess, tempfile
from pathlib import Path

# Test the transfer itself, not just the two degree inequalities or a
# matching: retain every original red edge's identity through all 11 rounds.
def audit(word, red):
    n=len(word)
    assert n==30
    E={(i,j) for i,j in combinations(range(n),2) if red(word[i],word[j])}
    tri=sum((i,j) in E and (j,k) in E and (i,k) in E
            for i,j,k in combinations(range(n),3))
    lab={e:e for e in E}
    moves=Counter()
    left,right=0,n-1
    rounds=[]
    for t in range(11):
        choices=[]
        if t%2==0:
            for j in range(left+1,right+1):
                i=next((i for i in range(left,j) if (i,j) not in lab),None)
                if i is not None: choices.append(((left,j),(i,j)))
        else:
            for i in range(left,right):
                j=next((j for j in range(right,i,-1) if (i,j) not in lab),None)
                if j is not None: choices.append(((i,right),(i,j)))
        rounds.append((len(choices),right-left))
        if len(choices)!=right-left:break
        for old,new in choices:
            if old==new:continue
            u,v=lab.pop(old)
            assert u<=new[0]<new[1]<=v and new not in lab
            if 6<=u<=24:assert new[0]==u
            if 6<=v<=24:assert new[1]==v
            lab[new]=(u,v)
            moves[u,v]+=1
        left+=t%2==0
        right-=t%2==1
        assert set(lab.values())==E and all(left<=i<j<=right for i,j in lab)
    full=len(rounds)==11 and all(a==b for a,b in rounds)
    classes=None
    if full:
        assert set(lab)==set(combinations(range(6,25),2))
        classes=Counter()
        for (i,j),(u,v) in lab.items():
            key=('left' if u<6 else 'core','right' if v>=25 else 'core')
            classes[key]+=1
            if key!=('core','core'): assert (i,j) not in E
        assert not any(j<=6 or i>=24 for i,j in E)
    B=[[int(i<j and (i,j) not in E) for j in range(n)] for i in range(n)]
    L=R=B
    counts={}
    for s in range(3,14):
        L,R=([[B[i][j]*sum(R[h][j] for h in range(i+1,j)) for j in range(n)] for i in range(n)],
             [[B[i][j]*sum(L[i][h] for h in range(i+1,j)) for j in range(n)] for i in range(n)])
        counts[s]=sum(map(sum,L))
    return dict(red=len(E),triangles=tri,AP12=counts[12],AP13=counts[13],
                rounds=rounds,full_transfer=full,
                final_label_classes=str(classes) if full else None,
                move_histogram=sorted(Counter(moves[e] for e in E).items()) if full else None)

control=audit(list(range(30)),lambda a,b:abs(a-b)>=12)
assert (control['red'],control['triangles'],control['AP12'],control['AP13'],control['full_transfer'])==(171,56,19,0,True)
print("positive transfer control (red iff distance >= 12):",control,flush=True)

# Seek a genuine triangle-free false positive for the full transfer test.
# This is only an example-finder; nonexistence claims come from the earlier
# exhaustive order searches, not this finite local search.
src=r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=uint32_t;
int n,g[11],w[11],stepv[11],degreev[11],word[30],bestword[30];
vector<uint16_t> adj;
mt19937 gen(472013);
int low(U x){return __builtin_ctz(x);}
void setup(){
    int S=1;
    for(int x=0;x<n;x++){
        stepv[x]=S;S*=1+w[x];degreev[x]=0;
        for(int m=g[x];m;m&=m-1)degreev[x]+=w[low(m)];
    }
    adj.assign(S,0);array<int,11>a{},d{};int p=0;
    for(int s=0;s<S;s++){
        for(int x=0;x<n;x++)if(a[x]<w[x]&&d[x]<=max(0,p-6)&&degreev[x]-d[x]<=max(0,24-p))
            adj[s]|=1<<x;
        if(s+1<S)for(int x=0;;x++){
            int z=a[x]==w[x]?-w[x]:1;a[x]+=z;p+=z;
            for(int m=g[x];m;m&=m-1)d[low(m)]+=z;
            if(z==1)break;
        }
    }
    for(int s=S-2;s>=0;s--)for(int m=adj[s];m;m&=m-1){
        int x=low(m),t=s+stepv[x];
        if(t!=S-1&&!adj[t])adj[s]^=1<<x;
    }
    assert(adj[0]);
}
void initialize(){
    int s=0;
    for(int p=0;p<30;p++){
        int m=adj[s],k=gen()%__builtin_popcount(m);
        while(k--)m&=m-1;
        int x=low(m);word[p]=x;s+=stepv[x];
    }
}
int score(){
    U rows[30],bad[11]{},mask=0;
    for(int i=29;i>=0;i--){
        rows[i]=mask&~bad[word[i]];
        U b=U(1)<<i;mask|=b;
        for(int m=g[word[i]];m;m&=m-1)bad[low(m)]|=b;
    }
    int lo=0,hi=29;
    for(int t=0;t<11;t++){
        if(t%2==0){
            U seen=0;
            for(int i=lo;i<hi;i++){U z=rows[i];rows[i]&=seen;seen|=z;}
            lo++;
        }else{
            for(int i=lo;i<hi;i++)if(rows[i])rows[i]^=U(1)<<(31-__builtin_clz(rows[i]));
            hi--;
        }
    }
    int v=0;for(int i=lo;i<hi;i++)v+=__builtin_popcount(rows[i]);
    return v;
}
bool ends(){
    int l=0,r=0;
    for(int i=0;i<7;i++){int x=word[i];if(g[x]&l)return false;l|=1<<x;}
    for(int i=24;i<30;i++){int x=word[i];if(g[x]&r)return false;r|=1<<x;}
    return true;
}
int main(){
    int id;
    while(cin>>id>>n){
        for(int x=0;x<n;x++)cin>>g[x];for(int x=0;x<n;x++)cin>>w[x];setup();
        int best=999;
        for(int walk=0;walk<128&&best;walk++){
            initialize();
            if(walk%4==3)copy(bestword,bestword+30,word);
            int cur=score();
            if(cur<best){best=cur;copy(word,word+30,bestword);}
            for(int t=0;t<16000&&best;t++){
                int i=gen()%30,j=gen()%30;
                if(t%4==0)j=min(29,i+1+int(gen()%4));
                if(word[i]==word[j])continue;
                swap(word[i],word[j]);
                if(!ends()){swap(word[i],word[j]);continue;}
                int s=score();
                if(s<best){best=s;copy(word,word+30,bestword);}
                if(s<=cur||(s==cur+1&&gen()%23==0)||(s==cur+2&&gen()%997==0))cur=s;
                else swap(word[i],word[j]);
            }
        }
        cout<<id<<" "<<best<<" ";
        for(int x:bestword)cout<<"0123456789A"[x];cout<<endl;
        if(!best)break;
    }
}
"""
g8=(44,112,193,81,138,131,14,52)
g11=(92,480,1793,897,417,1554,1539,1050,30,108,228)
instances={
    0:(g8,(1,1,5,5,5,2,5,6)), 27:(g8,(3,4,3,3,5,4,3,5)),
    28:(g11,(1,1,1,4,1,1,4,6,1,4,6)), 73:(g11,(1,1,1,5,1,4,2,4,1,6,4)),
    147:(g11,(1,2,1,4,1,2,4,5,1,4,5)), 227:(g11,(1,3,4,1,4,4,1,3,4,1,4)),
}
inp=''.join(' '.join(map(str,(i,len(g),*g,*w)))+'\n' for i,(g,w) in instances.items())
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p,e=Path(d)/"labels.cpp",Path(d)/"labels"
    p.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",str(e)],check=True)
    ans=subprocess.run([str(e)],text=True,input=inp,capture_output=True,check=True,timeout=240)
    for line in ans.stdout.splitlines():
        i,loss,word=line.split()
        g,w=instances[int(i)]
        v=[int(x,16) for x in word]
        assert [v.count(x) for x in range(len(w))]==list(w)
        a=audit(v,lambda x,y:g[x]>>y&1)
        assert a['red']==171 and a['triangles']==0 and a['full_transfer']==(int(loss)==0)
        print("graph",i,"word",word,"survivors",loss,"audit",a,flush=True)
```
