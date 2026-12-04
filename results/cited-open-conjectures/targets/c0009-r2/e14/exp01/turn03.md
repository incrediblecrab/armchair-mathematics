```python
from pathlib import Path
from itertools import combinations
from time import monotonic
import json, shutil, subprocess

# The exterior of the order imposes vertex-specific rank caps on the
# *unordered* middle, not just on a clique in it. Test all its red edges at once.
dirs = [p for p in Path(".").glob("ref194-*")
        if (p/"cases.json").is_file() and (p/"search.cpp").is_file()]
if not dirs:
    print("No prior experiment files in this run's cwd; rebuild the kernel from turns 1-2.")
else:
    work = max(dirs, key=lambda p: p.stat().st_mtime)
    cases = json.loads((work/"cases.json").read_text())
    src = (work/"search.cpp").read_text()
    extra = r'''
long long middlefail,stripfail,midcalls;
int sortedcap(const int *hist,int n){
    int p=0,z=0;
    for(int h=1;h<=13;h++)
        for(int k=0;k<hist[h];k++)z+=min(++p,h)-1;
    assert(p==n);
    return z;
}
bool necessary(int a,int b,int spent){
    ++midcalls;
    int n=32-a-b, ed2=0, plc[16]={},prc[16]={};
    int hl[14]={},hr[14]={},extra=0;
    // Scan the known left prefix as if the next right vertex were each
    // possible type. Keep a lower and upper bound on the incoming column
    // rank, valid even when other middle vertices precede it in the scan.
    for(int t=0;t<m;t++)if(avail[t]){
        int cap[2]={},charge=0;
        for(int side=0;side<2;side++){
            int lower=1,upper=1,k=side?b:a;
            for(int i=0;i<k;i++)if(!(adj[t]>>seqv[side][i]&1)){
                int rowlo=side?dr[a][i+1]:dl[i+1][b];
                int rowhi=min(13,2*i+2);
                // Both inputs to a red cell must be <=12 in an avoider.
                if(rowlo>12 || lower>12){++stripfail;return false;}
                rowhi=min(rowhi,12);
                charge+=max({0,rowlo-min(upper,12)-1,lower-rowhi-1});
                lower=max(lower,1+rowlo);
                upper=max(min(upper,12),1+rowhi);
            }
            cap[side]=14-lower;
        }
        extra+=avail[t]*charge;
        if(extra+spent>8){++stripfail;return false;}
        plc[t]=cap[0];prc[t]=cap[1];
        hl[plc[t]]+=avail[t];hr[prc[t]]+=avail[t];
        int reddeg=n-1;
        for(int j=0;j<m;j++)if(adj[t]>>j&1)reddeg-=avail[j];
        ed2+=avail[t]*reddeg;
    }
    // A chain ending at t as a right (left) exterior endpoint can be
    // continued by a middle chain starting there as greatest (least).
    // For any middle order, twice its red edge count is at most the sum
    // of its two boundary rank sums minus 2n. Even independently assigning
    // the most favorable positions to each orientation must accommodate it.
    if(ed2>sortedcap(hl,n)+sortedcap(hr,n)){++middlefail;return false;}
    // The identical inequality is necessary on every induced suborder.
    // Test removing a whole twin class, then the red 13-cliques intersected
    // with the remaining set and augmented by a whole outsider class.
    for(int d=0;d<m;d++)if(avail[d]){
        int q=avail[d],e=ed2-q*(q-1);
        for(int j=0;j<m;j++)if(j!=d && !(adj[d]>>j&1))e-=2*q*avail[j];
        hl[plc[d]]-=q;hr[prc[d]]-=q;
        bool ok=e<=sortedcap(hl,n-q)+sortedcap(hr,n-q);
        hl[plc[d]]+=q;hr[prc[d]]+=q;
        if(!ok){++middlefail;return false;}
    }
    for(int h=0;h<n13;h++){
        int C=cl[C13[h]],l[14]={},r[14]={},sz=0;
        for(int j=0;j<m;j++)if(avail[j] && (C>>j&1)){
            sz+=avail[j];l[plc[j]]+=avail[j];r[prc[j]]+=avail[j];
        }
        for(int d=0;d<m;d++)if(avail[d] && !(C>>d&1)){
            int q=avail[d],z=sz+q,e=z*(z-1),blue=C&adj[d];
            while(blue){int j=__builtin_ctz((unsigned)blue);blue&=blue-1;e-=2*q*avail[j];}
            l[plc[d]]+=q;r[prc[d]]+=q;
            bool ok=e<=sortedcap(l,z)+sortedcap(r,z);
            l[plc[d]]-=q;r[prc[d]]-=q;
            if(!ok){++middlefail;return false;}
        }
    }
    return true;
}
'''
    src = src.replace("void solve(int a,int b,int fin,int fout){",
                      extra+"\nvoid solve(int a,int b,int fin,int fout){")
    src = src.replace("if(local(aa,bb))solve(aa,bb,f,g);else pr[3]++;",
                      "if(necessary(aa,bb,g)){if(local(aa,bb))solve(aa,bb,f,g);else pr[3]++;}")
    src = src.replace('cout<<" reached";',
                      'cout<<" strip/middle/calls "<<stripfail<<" "<<middlefail<<" "<<midcalls<<" reached";')
    out = work/"middle.cpp"
    out.write_text(src)
    exe = (work/"middle").resolve()
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(out),
                    "-o",str(exe)],check=True)

    def trycase(i,msec,limit=250000000):
        d=cases[i]
        inp=" ".join(map(str,[len(d["w"]),len(d["cl"]),*d["adj"],*d["w"],*d["cl"]]))
        t=monotonic()
        p=subprocess.run([str(exe),str(limit),str(msec)],input=inp,text=True,
                         capture_output=True,check=True)
        print("case",i,"sec",round(monotonic()-t,2),p.stdout.strip(),flush=True)
        if "WITNESS " in p.stdout:
            line=next(l for l in p.stdout.splitlines() if l.startswith("WITNESS "))
            ml,mr,*v=map(int,line.split()[1:])
            assert [v.count(j) for j in range(len(d["w"]))]==d["w"]
            def blue(i,j):return d["adj"][v[i]]>>v[j]&1
            L,R={},{}
            for i in reversed(range(32)):
                L[i,i]=R[i,i]=1
                for j in range(i+1,32):
                    x,y=R[i,j-1],L[i+1,j]
                    L[i,j],R[i,j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
            mask=sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(32),2)))
            tr=sum(blue(i,j)&blue(j,k)&blue(i,k) for i,j,k in combinations(range(32),3))
            assert (max(L.values()),max(R.values()),tr)==(ml,mr,0) and max(ml,mr)<=13
            print("CERTIFICATE",hex(mask),"ranks",ml,mr,"triangles",tr,"of 4960",flush=True)
            return "SAT"
        return p.stdout.split()[0]

    for idx in (0,1,2,3,4,14,39,70,100,123):
        if trycase(idx,13000)=="SAT":break
```
