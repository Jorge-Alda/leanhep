I want to create a citizen science project for hep-ph, mostly for formalizing existing results in Lean, but also extend them. The users only would need a github account and any AI agent to contribute: during the onboarding process, the agent should take care of installing Lean and any other required tool. Take into account that users might use any provider, and usually on a token budget or "burn" some unused tokens in their subscription: design agents, skills and any other scaffolding should be totally provider-agnostic. The tasks for the users should be small, and end gracefully if they run out of tokens (for example, reporting partial results, or continuing from the last checkpoint in the next session). Contributions by users will be signed with github account, model name and reasoning effort.



Besides Lean, you should also include additional tooling: for example:

- Literature search and digestion: Search in inspire, download latex source code, locating equations, assumptions and validity limits and recording all of them, with references to the original paper (inspire key + line in the latex)

- Making reports of partial results and progress in markdown, with links to the literature references and/or the lean code

- Maintaining a scoreboard for users



Research topics will be decided by admins, never by regular users. For the first test I will propose only one topic, but the process to add new topics should be simple. As a first topic, I propose the recent claims by Garbrecht, Tamarit et el about the strong CP problem (arXiv: 2205.15093, 2403.00747, 2404.16026, 2511.04216) 