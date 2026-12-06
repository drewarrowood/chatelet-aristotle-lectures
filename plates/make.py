import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt, numpy as np
ink="#2b2118"; paper="#f4ecd8"
def fig():
    f,a=plt.subplots(figsize=(8,5),facecolor=paper); a.set_facecolor(paper)
    for s in a.spines.values(): s.set_color(ink)
    a.tick_params(colors=ink); return f,a
# I: balance and mirrored embryo
f,a=fig(); a.axis("off")
a.plot([1,5],[2,2],color=ink,lw=3); a.plot([3,3],[0.6,2],color=ink,lw=3); a.plot([2.6,3.4],[0.6,0.6],color=ink,lw=3)
for x in (1.3,4.7): a.add_patch(plt.Rectangle((x-.25,2),.5,.5,color=ink))
a.text(3,3.0,"Equal arms, equal weights: no reason for either side to fall",ha="center",color=ink,fontsize=11)
a.plot([7,7],[0.3,3.3],ls="--",color=ink)
a.add_patch(matplotlib.patches.Ellipse((7,1.8),2.2,3,fill=False,ec=ink,lw=2))
a.add_patch(plt.Circle((6.6,1.6),.28,color="#8b1e1e"))
a.text(7,-0.2,"Heart on the left: the asymmetry needs\nan asymmetric cause somewhere upstream",ha="center",color=ink,fontsize=10)
a.set_xlim(0,9); a.set_ylim(-0.8,3.6)
a.set_title("Plate I. Sufficient reason as symmetry",color=ink); f.savefig("plate-1-symmetry.png",dpi=150,bbox_inches="tight")
# II: Achilles partial sums vs halving a 64-cell body
f,(a,b)=plt.subplots(1,2,figsize=(10,4.5),facecolor=paper)
for ax in (a,b):
    ax.set_facecolor(paper); [s.set_color(ink) for s in ax.spines.values()]; ax.tick_params(colors=ink)
n=np.arange(0,9); a.step(n,np.cumsum(0.1**n),where="post",color=ink); a.axhline(10/9,ls="--",color="#8b1e1e")
a.text(1,10/9+0.01,"1 league and a ninth",color="#8b1e1e"); a.set_xlabel("stretch number",color=ink); a.set_ylabel("leagues run by Achilles",color=ink)
a.set_title("Geometric: infinitely many steps, finite sum",color=ink,fontsize=10)
k=np.arange(0,8); b.bar(k,64//2**k,color=ink); b.set_xlabel("halvings",color=ink); b.set_ylabel("cells in each piece",color=ink)
b.set_title("Physical: 64 cells, halving stops at 6",color=ink,fontsize=10)
f.suptitle("Plate II. A geometric truth and a physical error",color=ink); f.savefig("plate-2-continuum.png",dpi=150,bbox_inches="tight")
# III: time vs distance measures
f,a=fig(); v=np.linspace(0,2,50)
a.plot(v,v,color=ink,label="stopping time  ~ m v   (force summed over time)")
a.plot(v,v**2,color="#8b1e1e",label="stopping depth ~ m v²  (force summed over distance)")
a.scatter([1,2],[1,4],color="#8b1e1e"); a.scatter([2],[2],color=ink)
a.set_xlabel("speed (speed 1 = 1)",color=ink); a.set_ylabel("relative to speed 1",color=ink); a.legend(facecolor=paper)
a.set_title("Plate III. One ball, one clay, two measures (constant-resistance model)",color=ink)
f.savefig("plate-3-two-measures.png",dpi=150,bbox_inches="tight")
